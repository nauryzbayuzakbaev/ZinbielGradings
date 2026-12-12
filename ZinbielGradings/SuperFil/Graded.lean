import ZinbielGradings.SuperFil.Gr
import ZinbielGradings.SuperFil.Chain

/-!
# Generators of the associated graded superalgebra (Section 5.3)

Lemmas (fs:lem:chainodd), (fs:lem:chaineven), Proposition (fs:prop:graded) and the example
(fs:ex:dim4).  The element `x^{(k)}` of the paper is `lpow x k`.
-/

open Module

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

/-- A homogeneous element of `G_k` is the class of a homogeneous element of the same parity. -/
theorem Gr.exists_rep (hP : IsZinbielSuperalgebra P) {p : ZMod 2} {k : ℕ} {x : Gr hP}
    (hx : x ∈ Gr.part hP k) (hxp : x ∈ Gr.parity hP p) :
    ∃ z : leftPow K A k, (z : A) ∈ P p ∧ x = Gr.cls hP k z := by
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨z, hz, e⟩ := Gr.exists_coeff_eq hP hxp k
  refine ⟨z, hz, ?_⟩
  rw [Gr.coeff_cls, Submodule.Quotient.eq] at e
  rw [← sub_eq_zero, ← map_sub]
  exact (Gr.cls_eq_zero_iff hP _).2 e

/-- The element `x^{(k)}` is the class of `ℓ_k` of a representative. -/
theorem Gr.lpow_cls (hP : IsZinbielSuperalgebra P) (z : leftPow K A 1) {k : ℕ} (hk : 1 ≤ k) :
    lpow (Gr.cls hP 1 z) k = Gr.cls hP k ⟨lpow (z : A) k, lpow_mem_leftPow _ hk⟩ := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [lpow_succ _ hk, ih, Gr.cls_mul_cls]
    exact Gr.cls_congr hP (add_comm 1 k) (lpow_succ _ hk).symm

theorem Gr.lpow_cls_ne_zero_iff (hP : IsZinbielSuperalgebra P) (z : leftPow K A 1) {k : ℕ}
    (hk : 1 ≤ k) : lpow (Gr.cls hP 1 z) k ≠ 0 ↔ lpow (z : A) k ∉ leftPow K A (k + 1) := by
  rw [Gr.lpow_cls hP z hk, Ne, Gr.cls_eq_zero_iff]

/-- A basis of `G_1` is represented by a basis of `Z` modulo `Z²`. -/
theorem Gr.top_le_of_span (hP : IsZinbielSuperalgebra P) {x y : leftPow K A 1}
    (h : Submodule.span K {Gr.cls hP 1 x, Gr.cls hP 1 y} = Gr.part hP 1) :
    ⊤ ≤ Submodule.span K {(x : A), (y : A)} ⊔ leftPow K A 2 := by
  intro a _
  have ha : Gr.cls hP 1 ⟨a, Submodule.mem_top⟩ ∈ Gr.part hP 1 := ⟨_, rfl⟩
  rw [← h] at ha
  obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 ha
  rw [← map_smul, ← map_smul, ← map_add, eq_comm, ← sub_eq_zero, ← map_sub,
    Gr.cls_eq_zero_iff] at e
  have e' : a - (s • (x : A) + t • (y : A)) ∈ leftPow K A 2 := e
  rw [← add_sub_cancel (s • (x : A) + t • (y : A)) a]
  exact Submodule.add_mem_sup (Submodule.mem_span_pair.2 ⟨s, t, rfl⟩) e'

theorem hasChain_iff (hP : IsZinbielSuperalgebra P) (p : ZMod 2) :
    HasChain P n p ↔ ∃ x : Gr hP, x ∈ Gr.part hP 1 ∧ x ∈ Gr.parity hP p ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ≠ 0 := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨Gr.cls hP 1 ⟨x, Submodule.mem_top⟩, ⟨_, rfl⟩, Gr.cls_mem_parity hP _ hx,
      fun k hk hkn => (Gr.lpow_cls_ne_zero_iff hP _ hk).2 (h k hk hkn)⟩
  · rintro ⟨x, hx, hxp, h⟩
    obtain ⟨z, hz, rfl⟩ := Gr.exists_rep hP hx hxp
    exact ⟨z, hz, fun k hk hkn => (Gr.lpow_cls_ne_zero_iff hP _ hk).1 (h k hk hkn)⟩

/-- Lemma (fs:lem:chainodd): let `x, y` be a homogeneous basis of `G_1` with `x` odd, `xx ≠ 0`,
`yx = 0`, `y(xx) = 0`. Then `x^{(k)} ≠ 0` for `1 ≤ k ≤ n - 1`. -/
theorem chain_odd [CharZero K] (hP : IsZinbielSuperalgebra P)
    (hA : IsFiliform K A n) {x y : Gr hP} (hspan : Submodule.span K {x, y} = Gr.part hP 1)
    (hx : x ∈ Gr.parity hP 1) (hy : ∃ p, y ∈ Gr.parity hP p) (hxx : x * x ≠ 0) (hyx : y * x = 0)
    (hyxx : y * (x * x) = 0) : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ≠ 0 := by
  obtain ⟨p, hy⟩ := hy
  have hx1 : x ∈ Gr.part hP 1 := hspan ▸ Submodule.subset_span (by simp)
  have hy1 : y ∈ Gr.part hP 1 := hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨x, hx', rfl⟩ := Gr.exists_rep hP hx1 hx
  obtain ⟨y, hy', rfl⟩ := Gr.exists_rep hP hy1 hy
  rw [Gr.cls_mul_cls, Ne, Gr.cls_eq_zero_iff] at hxx
  rw [Gr.cls_mul_cls, Gr.cls_eq_zero_iff] at hyx
  rw [Gr.cls_mul_cls, Gr.cls_mul_cls, Gr.cls_eq_zero_iff] at hyxx
  exact fun k hk hkn => (Gr.lpow_cls_ne_zero_iff hP _ hk).2
    (Filtration.chain_odd hP hA (Gr.top_le_of_span hP hspan) hx' hy' hxx hyx hyxx hk hkn)

/-- Lemma (fs:lem:chaineven): let `x, y` be a homogeneous basis of `G_1` with `y` even, `yy ≠ 0`
and `xy = 0`. Then `y^{(k)} ≠ 0` for `1 ≤ k ≤ n - 1`. -/
theorem chain_even [CharZero K] (hP : IsZinbielSuperalgebra P)
    (hA : IsFiliform K A n) {x y : Gr hP} (hspan : Submodule.span K {x, y} = Gr.part hP 1)
    (hx : ∃ p, x ∈ Gr.parity hP p) (hy : y ∈ Gr.parity hP 0) (hyy : y * y ≠ 0)
    (hxy : x * y = 0) : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow y k ≠ 0 := by
  obtain ⟨p, hx⟩ := hx
  have hx1 : x ∈ Gr.part hP 1 := hspan ▸ Submodule.subset_span (by simp)
  have hy1 : y ∈ Gr.part hP 1 := hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨x, hx', rfl⟩ := Gr.exists_rep hP hx1 hx
  obtain ⟨y, hy', rfl⟩ := Gr.exists_rep hP hy1 hy
  rw [Gr.cls_mul_cls, Ne, Gr.cls_eq_zero_iff] at hyy
  rw [Gr.cls_mul_cls, Gr.cls_eq_zero_iff] at hxy
  exact fun k hk hkn => (Gr.lpow_cls_ne_zero_iff hP _ hk).2
    (Filtration.chain_even hP hA (Gr.top_le_of_span hP hspan) hx' hy' hyy hxy hk hkn)

/-- Proposition (fs:prop:graded): exactly one of the cases (A), (B) holds. -/
theorem graded_dichotomy [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P)
    (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) :
    ((∃ x : Gr hP, x ∈ Gr.part hP 1 ∧ x ∈ Gr.parity hP 1 ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ≠ 0) ∨
      (∃ y : Gr hP, y ∈ Gr.part hP 1 ∧ y ∈ Gr.parity hP 0 ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 → lpow y k ≠ 0)) ∧
    ¬ ((∃ x : Gr hP, x ∈ Gr.part hP 1 ∧ x ∈ Gr.parity hP 1 ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ≠ 0) ∧
      (∃ y : Gr hP, y ∈ Gr.part hP 1 ∧ y ∈ Gr.parity hP 0 ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 → lpow y k ≠ 0)) := by
  rw [← hasChain_iff hP 1, ← hasChain_iff hP 0]
  exact ⟨hasChain_or hP hA hn hodd, not_hasChain_and hP hA hn⟩

/-- Proposition (fs:prop:graded), the last statement of (B): if `y` is as in case (B), then `G_k` is
even for `k ≥ 2` and `G_1 = K y ⊕ K x` with `x` odd. -/
theorem graded_caseB [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P)
    (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) {y : Gr hP} (hy1 : y ∈ Gr.part hP 1)
    (hy0 : y ∈ Gr.parity hP 0) (hy : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow y k ≠ 0) :
    (∀ k, 2 ≤ k → Gr.part hP k ≤ Gr.parity hP 0) ∧
      ∃ x ∈ Gr.parity hP 1, LinearIndependent K ![y, x] ∧
        Submodule.span K {y, x} = Gr.part hP 1 := by
  have hB : HasChain P n 0 := (hasChain_iff hP 0).2 ⟨y, hy1, hy0, hy⟩
  have hfin := hA.finite
  refine ⟨?_, ?_⟩
  · rintro k hk _ ⟨z, rfl⟩
    have hle : leftPow K A k ≤ P 0 := fun w hw => by
      refine (isGradedSubspace_leftPow hP k).induction (p := fun w => w ∈ P 0)
        (fun i v hv hvi => ?_) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) w hw
      have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      rcases h01 i with rfl | rfl
      · exact hvi
      · rw [hB.eq_zero_of_odd hP hA hn hvi (leftPow_anti (by omega) hk hv)]
        exact Submodule.zero_mem _
    exact Gr.cls_mem_parity hP _ (hle z.2)
  · obtain ⟨x, hx, hx2⟩ := Filtration.exists_odd_not_mem hP hA (by omega) hodd
    have hx1 : Gr.cls hP 1 ⟨x, Submodule.mem_top⟩ ≠ 0 := fun h =>
      hx2 ((Gr.cls_eq_zero_iff hP _).1 h)
    have hxp : Gr.cls hP 1 ⟨x, Submodule.mem_top⟩ ∈ Gr.parity hP 1 := Gr.cls_mem_parity hP _ hx
    have hy' : y ≠ 0 := hy 1 le_rfl (by omega)
    have hli : LinearIndependent K ![y, Gr.cls hP 1 ⟨x, Submodule.mem_top⟩] := by
      refine (LinearIndependent.pair_iff' hy').2 fun a ha => hx1 ?_
      by_contra hne
      exact absurd ((Gr.isSuperalgebra hP).degree_unique hne hxp
        (ha ▸ Submodule.smul_mem _ _ hy0)) (by decide)
    refine ⟨_, hxp, hli, ?_⟩
    have hf2 : finrank K (Gr.part hP 1) = 2 := by
      rw [Gr.finrank_part hP hA (by omega) 1 le_rfl, ite_eq_left rfl]
    have : FiniteDimensional K (Gr.part hP 1) := Module.finite_of_finrank_pos (by omega)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [hy1, ⟨_, rfl⟩]
    · rw [hf2]
      have := finrank_span_eq_card hli
      rwa [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
        Set.union_empty, Set.singleton_union] at this

/-! ### The example of dimension 4 -/

/-- The products of (fs:ex:dim4) in the basis `e_1 = x`, `e_2 = y`, `e_3`, `e_4`, where `e_3`, `e_4`
are the vectors `e_2`, `e_3` of the paper: `xy = e_3`, `yx = -e_3`, `y e_3 = e_4`. -/
def dimFourMul (i j k : ℕ) : ℤ :=
  if i = 1 ∧ j = 2 ∧ k = 3 then 1
  else if i = 2 ∧ j = 1 ∧ k = 3 then -1
  else if i = 2 ∧ j = 3 ∧ k = 4 then 1
  else 0

/-- Example (fs:ex:dim4); `y = e_2` is even, the other basis vectors are odd. -/
def dimFour (K : Type*) [Field K] : Table K 4 :=
  .ofNat 4 (fun i j k => (dimFourMul i j k : K)) fun i => if i = 2 then 0 else 1

/-- Example (fs:ex:dim4): `Z` is a filiform Zinbiel superalgebra of dimension `4`,
`Z² = ⟨e_3, e_4⟩`, `Z³ = ⟨e_4⟩`, `Z⁴ = 0`, and `aa = 0` for every homogeneous `a ∈ Z`. -/
theorem dimFour_properties (K : Type*) [Field K] :
    IsZinbielSuperalgebra (dimFour K).parity ∧ IsFiliform K (dimFour K).Alg 4 ∧
      (dimFour K).parity 1 ≠ ⊥ ∧
      leftPow K (dimFour K).Alg 2 =
        Submodule.span K {(dimFour K).vec 3, (dimFour K).vec 4} ∧
      leftPow K (dimFour K).Alg 3 = Submodule.span K {(dimFour K).vec 4} ∧
      leftPow K (dimFour K).Alg 4 = ⊥ ∧
      ∀ p, ∀ a ∈ (dimFour K).parity p, a * a = 0 := by
  have hmul : ∀ i j, 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 4 → (dimFour K).vec i * (dimFour K).vec j =
      (dimFourMul i j 3 : K) • (dimFour K).vec 3 + (dimFourMul i j 4 : K) • (dimFour K).vec 4 := by
    intro i j hi hin hj hjn
    funext k
    rw [dimFour, Table.ofNat_vec_mul_vec_apply, Table.add_apply, Table.smul_apply,
      Table.smul_apply, ite_eq_left ⟨hi, hin, hj, hjn⟩]
    interval_cases i <;> interval_cases j <;> fin_cases k <;> simp [dimFourMul, Table.vec]
  have m12 : (dimFour K).vec 1 * (dimFour K).vec 2 = (dimFour K).vec 3 := by
    rw [hmul 1 2 (by omega) (by omega) (by omega) (by omega)]; simp [dimFourMul]
  have m21 : (dimFour K).vec 2 * (dimFour K).vec 1 = -(dimFour K).vec 3 := by
    rw [hmul 2 1 (by omega) (by omega) (by omega) (by omega)]; simp [dimFourMul]
  have m23 : (dimFour K).vec 2 * (dimFour K).vec 3 = (dimFour K).vec 4 := by
    rw [hmul 2 3 (by omega) (by omega) (by omega) (by omega)]; simp [dimFourMul]
  have m0 : ∀ i j, 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 4 → ¬ (i = 1 ∧ j = 2) → ¬ (i = 2 ∧ j = 1) →
      ¬ (i = 2 ∧ j = 3) → (dimFour K).vec i * (dimFour K).vec j = 0 := by
    intro i j hi hin hj hjn h1 h2 h3
    rw [hmul i j hi hin hj hjn]
    have e1 : dimFourMul i j 3 = 0 := by
      unfold dimFourMul; split_ifs <;> omega
    have e2 : dimFourMul i j 4 = 0 := by
      unfold dimFourMul; split_ifs <;> omega
    rw [e1, e2]; simp
  have hS : IsSuperalgebra (dimFour K).parity := by
    refine Table.isSuperalgebra_parity _ fun i j k h => ?_
    have hd : ∀ i j k : Fin 4, dimFourMul (i + 1) (j + 1) (k + 1) ≠ 0 →
        (if (k : ℕ) + 1 = 2 then (0 : ZMod 2) else 1) =
          (if (i : ℕ) + 1 = 2 then 0 else 1) + (if (j : ℕ) + 1 = 2 then 0 else 1) := by
      decide
    refine hd i j k fun h0 => h ?_
    change ((dimFourMul (i + 1) (j + 1) (k + 1) : ℤ) : K) = 0
    rw [h0, Int.cast_zero]
  have hZ : IsZinbielSuperalgebra (dimFour K).parity := by
    refine isZinbielSuperalgebra_of_basis hS (dimFour K).e (dimFour K).par (fun i => ?_)
      fun i j k => ?_
    · rw [Table.parity_eq_span]
      exact Submodule.subset_span ⟨i, rfl, rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hl : (dimFour K).e i * (dimFour K).e j * (dimFour K).e k = 0 := by
      rw [← Table.vec_succ, ← Table.vec_succ, ← Table.vec_succ,
        hmul _ _ (by omega) (by omega) (by omega) (by omega), add_mul, smul_mul_assoc,
        smul_mul_assoc, m0 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), m0 4 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), smul_zero, smul_zero, add_zero]
    rw [hl]
    by_cases h : ((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0)
    · have hs : koszulSign ((dimFour K).par j) ((dimFour K).par k) = 1 := by
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        · simp only [dimFour, Table.ofNat, h, h']
          decide
      rw [hs, one_smul, ← mul_add, ← Table.vec_succ, ← Table.vec_succ, ← Table.vec_succ]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, h']
        change 0 = _ * ((dimFour K).vec 1 * (dimFour K).vec 2 +
          (dimFour K).vec 2 * (dimFour K).vec 1)
        rw [m12, m21, add_neg_cancel, mul_zero]
      · rw [h, h']
        change 0 = _ * ((dimFour K).vec 2 * (dimFour K).vec 1 +
          (dimFour K).vec 1 * (dimFour K).vec 2)
        rw [m12, m21, neg_add_cancel, mul_zero]
    · have key : ∀ a b : Fin 4, ¬ (((a : ℕ) = 0 ∧ (b : ℕ) = 1) ∨ ((a : ℕ) = 1 ∧ (b : ℕ) = 0)) →
          (dimFour K).e i * ((dimFour K).e a * (dimFour K).e b) = 0 := by
        intro a b hab
        have ha := a.isLt
        have hb := b.isLt
        rw [← Table.vec_succ, ← Table.vec_succ, ← Table.vec_succ]
        by_cases h23 : (a : ℕ) + 1 = 2 ∧ (b : ℕ) + 1 = 3
        · rw [h23.1, h23.2, m23]
          exact m0 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [m0 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            mul_zero]
      rw [key j k h, key k j (by tauto), smul_zero, add_zero]
  have hset : ∀ a b : ℕ, a ≤ b → b ≤ a + 1 → (dimFour K).vec '' Set.Icc a b =
      {(dimFour K).vec a, (dimFour K).vec b} := by
    intro a b h1 h2
    have : Set.Icc a b = {a, b} := by
      ext x
      simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [this, Set.image_pair]
  have hv3 : (dimFour K).vec 3 ∈ Submodule.span K ((dimFour K).vec '' Set.Icc 3 4) :=
    Submodule.subset_span ⟨3, by simp, rfl⟩
  have hv4 : (dimFour K).vec 4 ∈ Submodule.span K ((dimFour K).vec '' Set.Icc 3 4) :=
    Submodule.subset_span ⟨4, by simp, rfl⟩
  have hp2 : leftPow K (dimFour K).Alg 2 =
      Submodule.span K ((dimFour K).vec '' Set.Icc 3 4) := by
    change Submodule.map₂ _ ⊤ ⊤ = _
    rw [← (dimFour K).span_vec_eq_top, Submodule.map₂_span_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      change (dimFour K).vec i * (dimFour K).vec j ∈ Submodule.span K _
      rw [hmul i j hi.1 hi.2 hj.1 hj.2]
      exact add_mem (Submodule.smul_mem _ _ hv3) (Submodule.smul_mem _ _ hv4)
    · rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
      obtain rfl | rfl : m = 3 ∨ m = 4 := by omega
      · exact Submodule.subset_span ⟨_, ⟨1, by simp, rfl⟩, _, ⟨2, by simp, rfl⟩, m12⟩
      · exact Submodule.subset_span ⟨_, ⟨2, by simp, rfl⟩, _, ⟨3, by simp, rfl⟩, m23⟩
  have hp3 : leftPow K (dimFour K).Alg 3 =
      Submodule.span K ((dimFour K).vec '' Set.Icc 4 4) := by
    change Submodule.map₂ _ ⊤ (leftPow K _ 2) = _
    rw [hp2, ← (dimFour K).span_vec_eq_top, Submodule.map₂_span_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      have := hi.1
      have := hi.2
      have := hj.1
      have := hj.2
      change (dimFour K).vec i * (dimFour K).vec j ∈ Submodule.span K _
      by_cases h : i = 2 ∧ j = 3
      · rw [h.1, h.2, m23]
        exact Submodule.subset_span ⟨4, by simp, rfl⟩
      · rw [m0 i j (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) h]
        exact Submodule.zero_mem _
    · rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
      obtain rfl : m = 4 := by omega
      exact Submodule.subset_span ⟨_, ⟨2, by simp, rfl⟩, _, ⟨3, by simp, rfl⟩, m23⟩
  have hp4 : leftPow K (dimFour K).Alg 4 = ⊥ := by
    change Submodule.map₂ _ ⊤ (leftPow K _ 3) = _
    rw [hp3, ← (dimFour K).span_vec_eq_top, Submodule.map₂_span_span, Submodule.span_eq_bot]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have := hi.1
    have := hi.2
    have := hj.1
    have := hj.2
    exact m0 i j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hZ, ⟨Module.Finite.of_basis (dimFour K).e, ?_, fun k hk hk4 => ?_⟩, ?_, ?_, ?_, hp4, ?_⟩
  · rw [finrank_eq_card_basis (dimFour K).e, Fintype.card_fin]
  · obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · rw [hp2, Table.finrank_span_vec _ (by omega) le_rfl]
    · rw [hp3, Table.finrank_span_vec _ (by omega) le_rfl]
    · rw [hp4, finrank_bot]
  · intro h
    have := (dimFour K).vec_mem_parity (k := 1) le_rfl (by omega)
    have e : (dimFour K).par ⟨1 - 1, by omega⟩ = 1 := rfl
    rw [e, h, Submodule.mem_bot] at this
    exact (dimFour K).vec_ne_zero le_rfl (by omega) this
  · rw [hp2, hset 3 4 (by omega) (by omega)]
  · rw [hp3, hset 4 4 le_rfl (by omega), Set.pair_eq_singleton]
  · intro p a ha
    have ha' : ∀ i, (dimFour K).par i ≠ p → a i = 0 := ha
    have h12 : a 1 = 0 ∨ a 2 = 0 := by
      by_cases hp : (dimFour K).par 1 = p
      · refine Or.inr (ha' 2 fun h => ?_)
        rw [← hp] at h
        exact absurd h (by simp only [dimFour, Table.ofNat]; decide)
      · exact Or.inl (ha' 1 hp)
    funext k
    rw [Table.mul_apply, Table.zero_apply]
    simp only [Fin.sum_univ_four]
    have e : ∀ i j k, (dimFour K).γ i j k = (dimFourMul (i + 1) (j + 1) (k + 1) : K) :=
      fun _ _ _ => rfl
    simp only [e]
    rcases h12 with h | h <;> fin_cases k <;> simp [dimFourMul, h, mul_comm]

/-- Example (fs:ex:dim4): neither (A) nor (B) of (fs:prop:graded) holds for `n = 4`. -/
theorem dimFour_counterexample (K : Type*) [Field K]
    (hP : IsZinbielSuperalgebra (dimFour K).parity) (p : ZMod 2) :
    ¬ ∃ x : Gr hP, x ∈ Gr.part hP 1 ∧ x ∈ Gr.parity hP p ∧
      ∀ k, 1 ≤ k → k ≤ 4 - 1 → lpow x k ≠ 0 := by
  rintro ⟨x, hx, hxp, h⟩
  obtain ⟨z, hz, rfl⟩ := Gr.exists_rep hP hx hxp
  refine (Gr.lpow_cls_ne_zero_iff hP z (k := 2) (by omega)).1 (h 2 (by omega) (by omega)) ?_
  change (z : (dimFour K).Alg) * z ∈ _
  rw [(dimFour_properties K).2.2.2.2.2.2 p z hz]
  exact Submodule.zero_mem _

end ZinbielGradings
