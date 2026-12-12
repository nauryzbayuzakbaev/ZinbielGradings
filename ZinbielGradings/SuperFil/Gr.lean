import ZinbielGradings.SuperFil.Exist

/-!
# The associated graded superalgebra (Section 5.3)

For a Zinbiel superalgebra `Z = (A, P)` this file constructs `gr Z = ⨁ Z^k / Z^{k+1}` with the
product `(a + Z^{i+1})(b + Z^{j+1}) = ab + Z^{i+j+1}` and the induced parity.  The component with
index `0` is `Z^0 / Z^1 = 0`, because `Z^0 = Z^1 = Z` by convention.
-/

open Module DirectSum

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A}

/-- `G_k = Z^k / Z^{k+1}`. -/
abbrev GrPart (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (k : ℕ) : Type _ :=
  leftPow K A k ⧸ (leftPow K A (k + 1)).submoduleOf (leftPow K A k)

/-- `Z^i Z^j ⊆ Z^{i+j}`, also for the junk values `i = 0` and `j = 0`. -/
theorem mul_mem_leftPow_add (hP : IsZinbielSuperalgebra P) {i j : ℕ} {x y : A}
    (hx : x ∈ leftPow K A i) (hy : y ∈ leftPow K A j) : x * y ∈ leftPow K A (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Submodule.mem_top
  · rw [zero_add]
    exact leftPow_succ_le hj (by
      rw [add_comm]
      exact mul_mem_leftPow hP le_rfl hj (Submodule.mem_top : x ∈ leftPow K A 1) hy)
  · exact leftPow_succ_le (by omega)
      (mul_mem_leftPow hP hi le_rfl hx (Submodule.mem_top : y ∈ leftPow K A 1))
  · exact mul_mem_leftPow hP hi hj hx hy

/-- The product `G_i × G_j → G_{i+j}`. -/
def grMul (hP : IsZinbielSuperalgebra P) (i j : ℕ) :
    GrPart K A i →ₗ[K] GrPart K A j →ₗ[K] GrPart K A (i + j) :=
  Submodule.liftQ _
    (LinearMap.mk₂ K (fun (a : leftPow K A i) (y : GrPart K A j) =>
      Submodule.mapQ ((leftPow K A (j + 1)).submoduleOf (leftPow K A j))
        ((leftPow K A (i + j + 1)).submoduleOf (leftPow K A (i + j)))
        ((LinearMap.mulLeft K (a : A)).restrict fun _ hb => mul_mem_leftPow_add hP a.2 hb)
        (fun b hb => by
          have := mul_mem_leftPow_add hP a.2 (Submodule.mem_comap.1 hb)
          exact this) y)
      (fun a a' y => by
        induction y using Submodule.Quotient.induction_on with
        | _ b => exact congrArg Submodule.Quotient.mk (Subtype.ext (add_mul _ _ _)))
      (fun c a y => by
        induction y using Submodule.Quotient.induction_on with
        | _ b => exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc _ _ _)))
      (fun a y y' => map_add _ _ _) (fun c a y => map_smul _ _ _))
    (fun a ha => by
      refine LinearMap.ext fun y => ?_
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 ?_)
        have := mul_mem_leftPow_add hP (Submodule.mem_comap.1 ha) b.2
        rw [show i + 1 + j = i + j + 1 by omega] at this
        exact this)

/-- The associated graded superalgebra `gr Z = ⨁ G_k`. -/
def Gr (_ : IsZinbielSuperalgebra P) : Type _ := ⨁ k : ℕ, GrPart K A k

namespace Gr

variable (hP : IsZinbielSuperalgebra P)

instance : AddCommGroup (Gr hP) := inferInstanceAs (AddCommGroup (⨁ k : ℕ, GrPart K A k))
instance : Module K (Gr hP) := inferInstanceAs (Module K (⨁ k : ℕ, GrPart K A k))

/-- The product `G_i × G_j → gr Z` with exchanged arguments. -/
noncomputable def mulAux (i j : ℕ) : GrPart K A j →ₗ[K] GrPart K A i →ₗ[K] Gr hP :=
  LinearMap.flip ((grMul hP i j).compr₂ (DirectSum.lof K ℕ (GrPart K A) (i + j)))

/-- The product `G_i × gr Z → gr Z`. -/
noncomputable def mulLeft (i : ℕ) : GrPart K A i →ₗ[K] Gr hP →ₗ[K] Gr hP :=
  LinearMap.flip (DirectSum.toModule K ℕ _ (mulAux hP i))

/-- The product of `gr Z` as a bilinear map. -/
noncomputable def mulMap : Gr hP →ₗ[K] Gr hP →ₗ[K] Gr hP :=
  DirectSum.toModule K ℕ _ (mulLeft hP)

noncomputable instance : NonUnitalNonAssocRing (Gr hP) where
  __ := (inferInstance : AddCommGroup (Gr hP))
  mul x y := mulMap hP x y
  left_distrib x y z := map_add _ _ _
  right_distrib x y z := by
    change mulMap hP (x + y) z = mulMap hP x z + mulMap hP y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change mulMap hP 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero _

noncomputable instance : IsScalarTower K (Gr hP) (Gr hP) := ⟨fun c x y => by
  change mulMap hP (c • x) y = c • mulMap hP x y
  rw [map_smul, LinearMap.smul_apply]⟩

noncomputable instance : SMulCommClass K (Gr hP) (Gr hP) := ⟨fun c x y => by
  change c • mulMap hP x y = mulMap hP x (c • y)
  rw [map_smul]⟩

/-- The class `z + Z^{k+1}` of `z ∈ Z^k`. -/
noncomputable def cls (k : ℕ) : leftPow K A k →ₗ[K] Gr hP :=
  (DirectSum.lof K ℕ (GrPart K A) k).comp (Submodule.mkQ _)

/-- The subspace `G_k` of `gr Z`. -/
noncomputable def part (k : ℕ) : Submodule K (Gr hP) := LinearMap.range (cls hP k)

/-- The parity of `gr Z`: the classes of homogeneous elements are homogeneous. -/
noncomputable def parity (p : ZMod 2) : Submodule K (Gr hP) :=
  Submodule.span K {g | ∃ (k : ℕ) (z : leftPow K A k), (z : A) ∈ P p ∧ g = cls hP k z}

theorem cls_mul_cls {i j : ℕ} (a : leftPow K A i) (b : leftPow K A j) :
    cls hP i a * cls hP j b = cls hP (i + j) ⟨a * b, mul_mem_leftPow_add hP a.2 b.2⟩ := by
  have h1 : mulMap hP (cls hP i a) = mulLeft hP i (Submodule.Quotient.mk a) :=
    DirectSum.toModule_lof K i _
  have h2 : DirectSum.toModule K ℕ _ (mulAux hP i) (cls hP j b) =
      mulAux hP i j (Submodule.Quotient.mk b) := DirectSum.toModule_lof K j _
  exact (LinearMap.congr_fun h1 (cls hP j b)).trans
    (LinearMap.congr_fun h2 (Submodule.Quotient.mk a))

/-- The component of an element of `gr Z` in `Z^k / Z^{k+1}`. -/
noncomputable def coeff (k : ℕ) : Gr hP →ₗ[K] GrPart K A k :=
  DirectSum.component K ℕ (GrPart K A) k

theorem coeff_cls (k : ℕ) (z : leftPow K A k) :
    coeff hP k (cls hP k z) = Submodule.Quotient.mk z := by
  exact DirectSum.component.lof_self K k _

theorem coeff_cls_of_ne {k l : ℕ} (h : l ≠ k) (z : leftPow K A l) :
    coeff hP k (cls hP l z) = 0 := by
  classical
  exact (DirectSum.component.of K (M := GrPart K A) k l (Submodule.Quotient.mk z)).trans
    (dite_eq_right h)

theorem ext_coeff {g h : Gr hP} (H : ∀ k, coeff hP k g = coeff hP k h) : g = h :=
  DirectSum.ext_component K H

theorem cls_eq_zero_iff {k : ℕ} (z : leftPow K A k) :
    cls hP k z = 0 ↔ (z : A) ∈ leftPow K A (k + 1) := by
  constructor
  · intro h
    have := congrArg (coeff hP k) h
    rw [coeff_cls, map_zero, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h
    have : (Submodule.Quotient.mk z : GrPart K A k) = 0 := (Submodule.Quotient.mk_eq_zero _).2 h
    change DirectSum.lof K ℕ (GrPart K A) k (Submodule.Quotient.mk z) = 0
    rw [this, map_zero]

theorem cls_congr {k l : ℕ} (h : k = l) {z : leftPow K A k} {w : leftPow K A l}
    (hzw : (z : A) = w) : cls hP k z = cls hP l w := by
  subst h
  rw [Subtype.ext hzw]

/-- `gr Z` is spanned by the classes of elements. -/
theorem induction {p : Gr hP → Prop} (g : Gr hP) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (h : ∀ k z, p (cls hP k z)) : p g := by
  classical
  refine DirectSum.induction_on (motive := p) g h0 (fun k x => ?_) hadd
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact h k z

theorem cls_mem_parity {p : ZMod 2} {k : ℕ} (z : leftPow K A k) (hz : (z : A) ∈ P p) :
    cls hP k z ∈ parity hP p :=
  Submodule.subset_span ⟨k, z, hz, rfl⟩

/-- The components of an element of parity `p` are classes of elements of parity `p`. -/
theorem exists_coeff_eq {p : ZMod 2} {g : Gr hP} (hg : g ∈ parity hP p) (k : ℕ) :
    ∃ z : leftPow K A k, (z : A) ∈ P p ∧ coeff hP k g = Submodule.Quotient.mk z := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, z, hz, rfl⟩ := hg
    by_cases h : l = k
    · subst h
      exact ⟨z, hz, coeff_cls hP l z⟩
    · exact ⟨0, Submodule.zero_mem _, by
        rw [coeff_cls_of_ne hP h, Submodule.Quotient.mk_zero]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, Submodule.Quotient.mk_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, e⟩ := hx
    obtain ⟨w, hw, e'⟩ := hy
    exact ⟨z + w, Submodule.add_mem _ hz hw, by rw [map_add, e, e', Submodule.Quotient.mk_add]⟩
  | smul c x _ hx =>
    obtain ⟨z, hz, e⟩ := hx
    exact ⟨c • z, Submodule.smul_mem _ _ hz, by rw [map_smul, e, Submodule.Quotient.mk_smul]⟩

theorem mem_leftPow_of_sub_mem {p q : ZMod 2} (hpq : p ≠ q) {z w : A} (hz : z ∈ P p) (hw : w ∈ P q)
    (hP : IsZinbielSuperalgebra P) {k : ℕ} (h : z - w ∈ leftPow K A k) : z ∈ leftPow K A k := by
  have hS := hP.isSuperalgebra
  have := (hS.isGradedSubspace_iff _).1 (isGradedSubspace_leftPow hP k) _ h p
  rwa [map_sub, hS.component_of_mem hz, hS.component_of_mem_ne hw hpq.symm, sub_zero] at this

/-- `gr Z` is a superalgebra. -/
theorem isSuperalgebra : IsSuperalgebra (parity hP) := by
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine (iSupIndep_pair (i := (0 : ZMod 2)) (j := 1) (by decide) h01).2 ?_
    rw [Submodule.disjoint_def]
    intro g h0 h1
    refine ext_coeff hP fun k => ?_
    obtain ⟨z, hz, e⟩ := exists_coeff_eq hP h0 k
    obtain ⟨w, hw, e'⟩ := exists_coeff_eq hP h1 k
    rw [map_zero, e, Submodule.Quotient.mk_eq_zero]
    rw [e, Submodule.Quotient.eq] at e'
    exact mem_leftPow_of_sub_mem (by decide) hz hw hP e'
  · refine eq_top_iff.2 fun g _ => ?_
    refine induction hP g (Submodule.zero_mem _) (fun x y => Submodule.add_mem _) fun k z => ?_
    have key : ∀ x ∈ leftPow K A k, ∀ h : x ∈ leftPow K A k,
        cls hP k ⟨x, h⟩ ∈ ⨆ i, parity hP i := by
      refine (isGradedSubspace_leftPow hP k).induction (p := fun x => ∀ h : x ∈ leftPow K A k,
        cls hP k ⟨x, h⟩ ∈ ⨆ i, parity hP i) |> fun H => ?_
      have hsum := isGradedSubspace_leftPow hP k
      intro x hx
      have hx' := hsum hx
      have : x ∈ Submodule.map (leftPow K A k).subtype
          (Submodule.comap (cls hP k) (⨆ i, parity hP i)) := by
        refine (iSup_le fun i => ?_ : (⨆ i, leftPow K A k ⊓ P i) ≤ _) hx'
        rintro y ⟨hy, hyi⟩
        exact ⟨⟨y, hy⟩, Submodule.mem_iSup_of_mem i (cls_mem_parity hP _ hyi), rfl⟩
      obtain ⟨y, hy, rfl⟩ := this
      exact fun _ => hy
    exact key z z.2 z.2
  · intro i j x y hx hy
    have : Submodule.map₂ (LinearMap.mul K (Gr hP)) (parity hP i) (parity hP j) ≤
        parity hP (i + j) := by
      rw [parity, parity, Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, z, hz, rfl⟩, _, ⟨l, w, hw, rfl⟩, rfl⟩
      change cls hP k z * cls hP l w ∈ _
      rw [cls_mul_cls]
      exact cls_mem_parity hP _ (hP.isSuperalgebra.mul_mem hz hw)
    exact this (Submodule.apply_mem_map₂ _ hx hy)

/-- `gr Z` is a Zinbiel superalgebra. -/
theorem isZinbielSuperalgebra : IsZinbielSuperalgebra (parity hP) := by
  refine ⟨isSuperalgebra hP, ?_⟩
  intro i j k x y z hx hy hz
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h₁ h₂ => simp only [add_mul, h₁, h₂, smul_add]; abel
  | smul c x _ h₁ => simp only [smul_mul_assoc, h₁, smul_add, smul_comm c]
  | mem x hx =>
  obtain ⟨a, x, hx, rfl⟩ := hx
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂, smul_add]; abel
  | smul c y _ h₁ =>
    simp only [smul_mul_assoc, mul_smul_comm, h₁, smul_add, smul_comm c]
  | mem y hy =>
  obtain ⟨b, y, hy, rfl⟩ := hy
  induction hz using Submodule.span_induction with
  | zero => simp
  | add z z' _ _ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂, smul_add]; abel
  | smul c z _ h₁ =>
    simp only [smul_mul_assoc, mul_smul_comm, h₁, smul_add, smul_comm c]
  | mem z hz =>
  obtain ⟨c, z, hz, rfl⟩ := hz
  simp only [cls_mul_cls]
  have e1 : ((x : A) * (y * z)) ∈ leftPow K A (a + b + c) := by
    rw [add_assoc]; exact mul_mem_leftPow_add hP x.2 (mul_mem_leftPow_add hP y.2 z.2)
  have e2 : ((x : A) * (z * y)) ∈ leftPow K A (a + b + c) := by
    rw [show a + b + c = a + (c + b) by omega]
    exact mul_mem_leftPow_add hP x.2 (mul_mem_leftPow_add hP z.2 y.2)
  rw [cls_congr hP (show a + (b + c) = a + b + c by omega) (w := ⟨_, e1⟩) rfl,
    cls_congr hP (show a + (c + b) = a + b + c by omega) (w := ⟨_, e2⟩) rfl, ← map_zsmul, ← map_add]
  exact congrArg _ (Subtype.ext (hP.zinbiel hx hy hz))

/-- `G_i G_j ⊆ G_{i+j}`, and `gr Z` is the direct sum of the `G_k`. -/
theorem isGrading_part : IsGrading (part hP) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, rfl⟩ h
    have hle : (⨆ j, ⨆ _ : j ≠ i, part hP j) ≤ LinearMap.ker (coeff hP i) := by
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨w, rfl⟩
      exact coeff_cls_of_ne hP hj w
    have h0 := hle h
    rw [LinearMap.mem_ker, coeff_cls, Submodule.Quotient.mk_eq_zero] at h0
    exact (cls_eq_zero_iff hP z).2 h0
  · refine eq_top_iff.2 fun g _ => ?_
    exact induction hP g (Submodule.zero_mem _) (fun x y => Submodule.add_mem _)
      fun k z => Submodule.mem_iSup_of_mem k ⟨z, rfl⟩
  · rintro i j _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    rw [cls_mul_cls]
    exact ⟨_, rfl⟩

/-- `G_{k+1} = G_1 G_k` for `k ≥ 1`. -/
theorem part_succ {k : ℕ} (hk : 1 ≤ k) :
    part hP (k + 1) = Submodule.map₂ (LinearMap.mul K (Gr hP)) (part hP 1) (part hP k) := by
  refine le_antisymm ?_ (Submodule.map₂_le.2 fun x hx y hy => ?_)
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    have : z ∈ Submodule.map (leftPow K A (k + 1)).subtype (Submodule.comap (cls hP (k + 1))
        (Submodule.map₂ (LinearMap.mul K (Gr hP)) (part hP 1) (part hP k))) := by
      rw [leftPow_succ hk] at hz
      refine Submodule.map₂_le.2 (fun x _ y hy => ?_) hz
      have hx : x ∈ leftPow K A 1 := Submodule.mem_top
      have hxy : x * y ∈ leftPow K A (k + 1) := by
        rw [add_comm]; exact mul_mem_leftPow_add hP hx hy
      refine ⟨⟨x * y, hxy⟩, ?_, rfl⟩
      have := Submodule.apply_mem_map₂ (LinearMap.mul K (Gr hP))
        (show cls hP 1 ⟨x, hx⟩ ∈ part hP 1 from ⟨_, rfl⟩)
        (show cls hP k ⟨y, hy⟩ ∈ part hP k from ⟨_, rfl⟩)
      rw [LinearMap.mul_apply', cls_mul_cls] at this
      rw [SetLike.mem_coe, Submodule.mem_comap,
        cls_congr hP (add_comm k 1) (w := ⟨x * y, mul_mem_leftPow_add hP hx hy⟩) rfl]
      exact this
    obtain ⟨y, hy, rfl⟩ := this
    exact hy
  · have := (isGrading_part hP).mul_mem hx hy
    rwa [add_comm] at this

theorem finrank_submoduleOf_leftPow (k : ℕ) :
    finrank K ((leftPow K A (k + 1)).submoduleOf (leftPow K A k)) =
      finrank K (leftPow K A (k + 1)) := by
  have hle : leftPow K A (k + 1) ≤ leftPow K A k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_top
    · exact leftPow_succ_le hk
  exact (Submodule.submoduleOfEquivOfLe hle).finrank_eq

/-- `dim G_1 = 2`, `dim G_k = 1` for `2 ≤ k ≤ n - 1` and `G_k = 0` for `k ≥ n`. -/
theorem finrank_part {n : ℕ} (hA : IsFiliform K A n) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    finrank K (part hP k) = if k = 1 then 2 else if k < n then 1 else 0 := by
  have := hA.finite
  have hker : LinearMap.ker (cls hP k) = (leftPow K A (k + 1)).submoduleOf (leftPow K A k) :=
    Submodule.ext fun z => cls_eq_zero_iff hP z
  have h := LinearMap.finrank_range_add_finrank_ker (cls hP k)
  rw [hker, finrank_submoduleOf_leftPow] at h
  change finrank K (part hP k) + _ = _ at h
  have hZ : ∀ m, n ≤ m → finrank K (leftPow K A m) = 0 := fun m hm => by
    have h1 := Submodule.finrank_mono (leftPow_anti (K := K) (A := A) (by omega : 1 ≤ n) hm)
    have h2 := hA.finrank_leftPow n hn le_rfl
    omega
  split_ifs with h1 h2
  · subst h1
    have e1 : finrank K (leftPow K A 1) = n := (finrank_top K A).trans hA.finrank_eq
    have e2 := hA.finrank_leftPow 2 le_rfl hn
    rw [e1] at h
    change _ + finrank K (leftPow K A 2) = _ at h
    omega
  · have e1 := hA.finrank_leftPow k (by omega) h2.le
    have e2 := hA.finrank_leftPow (k + 1) (by omega) (by omega)
    omega
  · have e1 := hZ k (by omega)
    omega

/-- `dim (gr Z)_i = dim Z_i`. -/
theorem finrank_parity {n : ℕ} (hA : IsFiliform K A n) (hn : 2 ≤ n) (i : ZMod 2) :
    finrank K (parity hP i) = finrank K (P i) := by
  have := hA.finite
  -- the classes of the elements of `Z^k` of parity `i`
  let D : ℕ → Submodule K A := fun k => P i ⊓ leftPow K A k
  let f : ∀ k, D k →ₗ[K] Gr hP := fun k =>
    (cls hP k).comp (Submodule.inclusion (inf_le_right : D k ≤ leftPow K A k))
  let R : ℕ → Submodule K (Gr hP) := fun k => LinearMap.range (f k)
  let Q : ℕ → Submodule K (Gr hP) := fun m => ⨆ k ∈ Finset.range m, R k
  have hQs : ∀ m, Q (m + 1) = R m ⊔ Q m := fun m => by
    simp only [Q, Finset.range_add_one, Finset.iSup_insert]
  have hle : ∀ k, leftPow K A (k + 1) ≤ leftPow K A k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_top
    · exact leftPow_succ_le hk
  have hR : ∀ k, finrank K (R k) + finrank K (D (k + 1)) = finrank K (D k) := by
    intro k
    have h := LinearMap.finrank_range_add_finrank_ker (f k)
    have hDle : D (k + 1) ≤ D k := inf_le_inf_left _ (hle k)
    have hker : LinearMap.ker (f k) = (D (k + 1)).submoduleOf (D k) := by
      ext z
      rw [LinearMap.mem_ker]
      refine (cls_eq_zero_iff hP _).trans ?_
      exact ⟨fun h => ⟨z.2.1, h⟩, fun h => h.2⟩
    rw [hker, (Submodule.submoduleOfEquivOfLe hDle).finrank_eq] at h
    exact h
  have hfin : ∀ m, FiniteDimensional K (Q m) := by
    intro m
    induction m with
    | zero =>
      have : Q 0 = ⊥ := by simp [Q]
      rw [this]
      infer_instance
    | succ m ih => rw [hQs]; infer_instance
  have hcoef : ∀ m, ∀ k, m ≤ k → Q m ≤ LinearMap.ker (coeff hP k) := by
    intro m k hmk
    refine iSup₂_le fun l hl => ?_
    rintro _ ⟨w, rfl⟩
    exact coeff_cls_of_ne hP (by rw [Finset.mem_range] at hl; omega) _
  have hQ : ∀ m, finrank K (Q m) + finrank K (D m) = finrank K (D 0) := by
    intro m
    induction m with
    | zero =>
      have : Q 0 = ⊥ := by simp [Q]
      rw [this, finrank_bot, zero_add]
    | succ m ih =>
      have := hfin m
      have hd : R m ⊓ Q m = ⊥ := by
        rw [← disjoint_iff, Submodule.disjoint_def]
        rintro _ ⟨w, rfl⟩ h
        have h0 := hcoef m m le_rfl h
        rw [LinearMap.mem_ker] at h0
        change coeff hP m (cls hP m _) = 0 at h0
        rw [coeff_cls, Submodule.Quotient.mk_eq_zero] at h0
        exact (cls_eq_zero_iff hP _).2 h0
      have h := Submodule.finrank_sup_add_finrank_inf_eq (R m) (Q m)
      rw [hd, finrank_bot, ← hQs] at h
      have := hR m
      omega
  have hZ : ∀ m, n ≤ m → leftPow K A m = ⊥ := fun m hm => by
    rw [← Submodule.finrank_eq_zero]
    have h1 := Submodule.finrank_mono (leftPow_anti (K := K) (A := A) (by omega : 1 ≤ n) hm)
    have h2 := hA.finrank_leftPow n hn le_rfl
    omega
  have hpar : parity hP i = Q n := by
    refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun k _ => ?_)
    · rintro _ ⟨k, z, hz, rfl⟩
      by_cases hk : k < n
      · exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Finset.mem_range.2 hk)
          ⟨⟨z, hz, z.2⟩, rfl⟩)
      · have : z = 0 := Subtype.ext ((Submodule.mem_bot K).1 (hZ k (by omega) ▸ z.2))
        rw [this, map_zero]
        exact Submodule.zero_mem _
    · rintro _ ⟨w, rfl⟩
      exact cls_mem_parity hP _ w.2.1
  have hDn : finrank K (D n) = 0 := by
    have : D n = ⊥ := by simp only [D, hZ n le_rfl, inf_bot_eq]
    rw [this, finrank_bot]
  have hD0 : D 0 = P i := inf_top_eq _
  have := hQ n
  rw [hDn, hD0, ← hpar] at this
  exact this

end Gr

end ZinbielGradings
