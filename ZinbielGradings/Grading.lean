import ZinbielGradings.Basic

/-!
# Gradings by abelian groups

Gradings of (super)algebras, their equivalence, the elementary observations (O1)–(O6) and the
partition lemma (Section 1).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-! ### Homogeneous components -/

section Component

variable {ι : Type*} [Add ι] {𝒜 : ι → Submodule K A}

open Classical in
/-- The homogeneous component `v_i` of `v`, as a linear map `v ↦ v_i`. -/
noncomputable def IsGrading.component (h𝒜 : IsGrading 𝒜) (i : ι) : A →ₗ[K] A :=
  letI := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).2
    ⟨h𝒜.indep, h𝒜.iSup_eq_top⟩).chooseDecomposition
  (𝒜 i).subtype ∘ₗ DirectSum.component K ι (fun i => 𝒜 i) i ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem IsGrading.component_mem (h𝒜 : IsGrading 𝒜) (i : ι) (v : A) :
    h𝒜.component i v ∈ 𝒜 i := by
  simp only [IsGrading.component, LinearMap.comp_apply]
  exact Subtype.property _

theorem IsGrading.component_of_mem (h𝒜 : IsGrading 𝒜) {i : ι} {v : A} (hv : v ∈ 𝒜 i) :
    h𝒜.component i v = v := by
  classical
  let := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).2
    ⟨h𝒜.indep, h𝒜.iSup_eq_top⟩).chooseDecomposition
  exact DirectSum.decompose_of_mem_same 𝒜 hv

theorem IsGrading.component_of_mem_ne (h𝒜 : IsGrading 𝒜) {i j : ι} {v : A} (hv : v ∈ 𝒜 i)
    (hij : i ≠ j) : h𝒜.component j v = 0 := by
  classical
  let := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).2
    ⟨h𝒜.indep, h𝒜.iSup_eq_top⟩).chooseDecomposition
  exact DirectSum.decompose_of_mem_ne 𝒜 hv hij

theorem IsGrading.exists_finset_sum_component (h𝒜 : IsGrading 𝒜) (v : A) :
    ∃ s : Finset ι, (∀ i ∉ s, h𝒜.component i v = 0) ∧ ∑ i ∈ s, h𝒜.component i v = v := by
  classical
  let := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).2
    ⟨h𝒜.indep, h𝒜.iSup_eq_top⟩).chooseDecomposition
  refine ⟨(DirectSum.decompose 𝒜 v).support, fun i hi => ?_, DirectSum.sum_support_decompose 𝒜 v⟩
  have := DFinsupp.notMem_support_iff.1 hi
  change ((DirectSum.decompose 𝒜 v i : 𝒜 i) : A) = 0
  rw [this]; rfl

/-- Only finitely many components are nonzero, and `v = ∑ v_i`. -/
theorem IsGrading.finsum_component (h𝒜 : IsGrading 𝒜) (v : A) :
    (Function.support fun i => h𝒜.component i v).Finite ∧ ∑ᶠ i, h𝒜.component i v = v := by
  obtain ⟨s, hs, hsum⟩ := h𝒜.exists_finset_sum_component v
  have hsub : (Function.support fun i => h𝒜.component i v) ⊆ s := fun i hi => by
    by_contra h
    exact hi (hs i h)
  exact ⟨s.finite_toSet.subset hsub, by rw [finsum_eq_sum_of_support_subset _ hsub, hsum]⟩

/-- A subspace `W` is graded iff `w ∈ W` implies `w_i ∈ W` for all `i`. -/
theorem IsGrading.isGradedSubspace_iff (h𝒜 : IsGrading 𝒜) (W : Submodule K A) :
    IsGradedSubspace 𝒜 W ↔ ∀ w ∈ W, ∀ i, h𝒜.component i w ∈ W := by
  constructor
  · intro hW w hw j
    refine hW.induction (p := fun w => h𝒜.component j w ∈ W) (fun i x hx hxi => ?_)
      (by simp) (fun x y hx hy => by rw [map_add]; exact W.add_mem hx hy) w hw
    by_cases h : i = j
    · subst h; rwa [h𝒜.component_of_mem hxi]
    · rw [h𝒜.component_of_mem_ne hxi h]; exact W.zero_mem
  · intro h w hw
    obtain ⟨s, -, hs⟩ := h𝒜.exists_finset_sum_component w
    rw [← hs]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i ⟨h w hw i, h𝒜.component_mem i w⟩

end Component

/-! ### Gradings of superalgebras and their equivalence -/

/-- Definition (Section 1): a grading of the (super)algebra `(A, P)` by an abelian group `G`;
every homogeneous subspace is graded with respect to the parity. -/
structure Grading (P : ZMod 2 → Submodule K A) (G : Type*) [AddCommGroup G] where
  comp : G → Submodule K A
  isGrading : IsGrading comp
  parity : ∀ g, IsGradedSubspace P (comp g)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- For an ordinary algebra the parity condition in `Grading` is automatic. -/
theorem isGradedSubspace_trivialParity (W : Submodule K A) :
    IsGradedSubspace (trivialParity K A) W := by
  exact le_trans (by simp [trivialParity]) (le_iSup (fun i => W ⊓ trivialParity K A i) 0)

namespace Grading

variable {P : ZMod 2 → Submodule K A} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The support `Supp Γ = {g | A_g ≠ 0}`. -/
def support (Γ : Grading P G) : Set G := {g | Γ.comp g ≠ ⊥}

/-- Definition (g:def:equiv): equivalence of gradings. The groups `G` and `H` may differ. -/
def Equivalent (Γ : Grading P G) (Γ' : Grading P H) : Prop :=
  ∃ φ ∈ superAut P, ∃ σ : Γ.support ≃ Γ'.support,
    ∀ g : Γ.support, (Γ.comp g).map (φ : A →ₗ[K] A) = Γ'.comp (σ g)

/-- Isomorphism of gradings by the same group `G`: an automorphism `φ` of the (super)algebra with
`φ(A_g) = B_g` for all `g ∈ G`. -/
def Isomorphic (Γ Γ' : Grading P G) : Prop :=
  ∃ φ ∈ superAut P, ∀ g, (Γ.comp g).map (φ : A →ₗ[K] A) = Γ'.comp g

/-- A grading refines the parity if every homogeneous subspace is even or odd. -/
def RefinesParity (Γ : Grading P G) : Prop := ∀ g, ∃ i, Γ.comp g ≤ P i

/-- A grading is diagonal with respect to a basis if all basis vectors are homogeneous. -/
def IsDiagonal {ι : Type*} (Γ : Grading P G) (e : Basis ι K A) : Prop :=
  ∀ i, ∃ g, e i ∈ Γ.comp g

/-- `x` and `y` lie in the same homogeneous subspace of `Γ`. -/
def SameComponent (Γ : Grading P G) (x y : A) : Prop := ∃ g, x ∈ Γ.comp g ∧ y ∈ Γ.comp g

end Grading

/-! ### The observations (O1)–(O6)

(O1)–(O3) are stated for an arbitrary `IsGrading` family, so they apply both to a `G`-grading and
to the parity. -/

section Observations

variable {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule K A}

/-- (O1): if `W` is graded, `w ∈ W` and `lam w ≠ 0`, then some homogeneous component
`w_g ∈ W` satisfies `lam w_g ≠ 0`. -/
theorem IsGrading.exists_component_ne_zero (h𝒜 : IsGrading 𝒜) {W : Submodule K A}
    (hW : IsGradedSubspace 𝒜 W) (lam : A →ₗ[K] K) {w : A} (hw : w ∈ W) (h : lam w ≠ 0) :
    ∃ g, h𝒜.component g w ∈ W ∧ lam (h𝒜.component g w) ≠ 0 := by
  by_contra! hcon
  obtain ⟨s, -, hs⟩ := h𝒜.exists_finset_sum_component w
  refine h ?_
  rw [← hs, map_sum]
  exact Finset.sum_eq_zero fun g _ => hcon g ((h𝒜.isGradedSubspace_iff W).1 hW w hw g)

/-- (O1) for superalgebras: if `W` is also graded with respect to the parity and `lam` vanishes
on the elements of parity `p + 1`, the homogeneous element can be chosen of parity `p`. -/
theorem Grading.exists_homogeneous_ne_zero {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P)
    {G : Type*} [AddCommGroup G] (Γ : Grading P G) {W : Submodule K A}
    (hW : IsGradedSubspace Γ.comp W) (hWP : IsGradedSubspace P W) (lam : A →ₗ[K] K) (p : ZMod 2)
    (hlam : ∀ x ∈ P (p + 1), lam x = 0) {w : A} (hw : w ∈ W) (h : lam w ≠ 0) :
    ∃ g, ∃ v ∈ W, v ∈ Γ.comp g ∧ v ∈ P p ∧ lam v ≠ 0 := by
  obtain ⟨g, hgW, hg⟩ := Γ.isGrading.exists_component_ne_zero hW lam hw h
  have hgc := Γ.isGrading.component_mem g w
  set u := Γ.isGrading.component g w
  have hinf : IsGradedSubspace P (W ⊓ Γ.comp g) := (hP.isGradedSubspace_iff _).2 fun x hx i =>
    ⟨(hP.isGradedSubspace_iff _).1 hWP x hx.1 i,
      (hP.isGradedSubspace_iff _).1 (Γ.parity g) x hx.2 i⟩
  obtain ⟨q, hq, hq0⟩ := hP.exists_component_ne_zero hinf lam ⟨hgW, hgc⟩ hg
  have hqP := hP.component_mem q u
  have hpq : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
  rcases hpq p q with rfl | rfl
  · exact ⟨g, _, hq.1, hq.2, hqP, hq0⟩
  · exact absurd (hlam _ hqP) hq0

/-- The subspace `{w | w S ⊆ X}`. -/
def leftTransporter (S : Set A) (X : Submodule K A) : Submodule K A where
  carrier := {w | ∀ s ∈ S, w * s ∈ X}
  add_mem' ha hb s hs := by rw [add_mul]; exact X.add_mem (ha s hs) (hb s hs)
  zero_mem' s _ := by rw [zero_mul]; exact X.zero_mem
  smul_mem' c x hx s hs := by rw [smul_mul_assoc]; exact X.smul_mem c (hx s hs)

/-- The subspace `{w | S w ⊆ X}`. -/
def rightTransporter (S : Set A) (X : Submodule K A) : Submodule K A where
  carrier := {w | ∀ s ∈ S, s * w ∈ X}
  add_mem' ha hb s hs := by rw [mul_add]; exact X.add_mem (ha s hs) (hb s hs)
  zero_mem' s _ := by rw [mul_zero]; exact X.zero_mem
  smul_mem' c x hx s hs := by rw [mul_smul_comm]; exact X.smul_mem c (hx s hs)

/-- The subspace `{w | w s = s w for all s ∈ S}`. -/
def commutant (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (S : Set A) : Submodule K A where
  carrier := {w | ∀ s ∈ S, w * s = s * w}
  add_mem' ha hb s hs := by rw [add_mul, mul_add, ha s hs, hb s hs]
  zero_mem' s _ := by rw [zero_mul, mul_zero]
  smul_mem' c x hx s hs := by rw [smul_mul_assoc, mul_smul_comm, hx s hs]

theorem IsGrading.component_mul_of_mem (h𝒜 : IsGrading 𝒜) (g : ι) {t : ι} {s : A} (hs : s ∈ 𝒜 t)
    (w : A) : h𝒜.component (g + t) (w * s) = h𝒜.component g w * s := by
  refine h𝒜.isGradedSubspace_top.induction
    (p := fun w => h𝒜.component (g + t) (w * s) = h𝒜.component g w * s) (fun i x _ hx => ?_)
    (by simp) (fun x y hx hy => by rw [add_mul, map_add, map_add, add_mul, hx, hy]) w
    Submodule.mem_top
  by_cases h : i = g
  · subst h; rw [h𝒜.component_of_mem (h𝒜.mul_mem hx hs), h𝒜.component_of_mem hx]
  · rw [h𝒜.component_of_mem_ne (h𝒜.mul_mem hx hs) (by simpa using h),
      h𝒜.component_of_mem_ne hx h, zero_mul]

theorem IsGrading.component_mul_of_mem_left (h𝒜 : IsGrading 𝒜) (g : ι) {t : ι} {s : A}
    (hs : s ∈ 𝒜 t) (w : A) : h𝒜.component (g + t) (s * w) = s * h𝒜.component g w := by
  refine h𝒜.isGradedSubspace_top.induction
    (p := fun w => h𝒜.component (g + t) (s * w) = s * h𝒜.component g w) (fun i x _ hx => ?_)
    (by simp) (fun x y hx hy => by rw [mul_add, map_add, map_add, mul_add, hx, hy]) w
    Submodule.mem_top
  have hm : s * x ∈ 𝒜 (i + t) := add_comm t i ▸ h𝒜.mul_mem hs hx
  by_cases h : i = g
  · subst h; rw [h𝒜.component_of_mem hm, h𝒜.component_of_mem hx]
  · rw [h𝒜.component_of_mem_ne hm (by simpa using h), h𝒜.component_of_mem_ne hx h, mul_zero]

/-- (O2), first subspace. -/
theorem IsGrading.isGradedSubspace_leftTransporter (h𝒜 : IsGrading 𝒜) {S : Set A}
    (hS : ∀ s ∈ S, ∃ g, s ∈ 𝒜 g) {X : Submodule K A} (hX : IsGradedSubspace 𝒜 X) :
    IsGradedSubspace 𝒜 (leftTransporter S X) := by
  refine (h𝒜.isGradedSubspace_iff _).2 fun w hw g s hs => ?_
  obtain ⟨t, ht⟩ := hS s hs
  rw [← h𝒜.component_mul_of_mem g ht]
  exact (h𝒜.isGradedSubspace_iff X).1 hX _ (hw s hs) _

/-- (O2), second subspace. -/
theorem IsGrading.isGradedSubspace_rightTransporter (h𝒜 : IsGrading 𝒜) {S : Set A}
    (hS : ∀ s ∈ S, ∃ g, s ∈ 𝒜 g) {X : Submodule K A} (hX : IsGradedSubspace 𝒜 X) :
    IsGradedSubspace 𝒜 (rightTransporter S X) := by
  refine (h𝒜.isGradedSubspace_iff _).2 fun w hw g s hs => ?_
  obtain ⟨t, ht⟩ := hS s hs
  rw [← h𝒜.component_mul_of_mem_left g ht]
  exact (h𝒜.isGradedSubspace_iff X).1 hX _ (hw s hs) _

/-- (O2), third subspace. -/
theorem IsGrading.isGradedSubspace_commutant (h𝒜 : IsGrading 𝒜) {S : Set A}
    (hS : ∀ s ∈ S, ∃ g, s ∈ 𝒜 g) : IsGradedSubspace 𝒜 (commutant K S) := by
  refine (h𝒜.isGradedSubspace_iff _).2 fun w hw g s hs => ?_
  obtain ⟨t, ht⟩ := hS s hs
  rw [← h𝒜.component_mul_of_mem_left g ht, ← h𝒜.component_mul_of_mem g ht, hw s hs]

/-- (O2) for `S = A`: the subspace `{w | w A ⊆ X}`. -/
theorem IsGrading.isGradedSubspace_leftTransporter_univ (h𝒜 : IsGrading 𝒜) {X : Submodule K A}
    (hX : IsGradedSubspace 𝒜 X) : IsGradedSubspace 𝒜 (leftTransporter Set.univ X) := by
  have : leftTransporter Set.univ X = leftTransporter {s | ∃ g, s ∈ 𝒜 g} X := by
    refine le_antisymm (fun w hw s _ => hw s trivial) fun w hw s _ => ?_
    exact h𝒜.isGradedSubspace_top.induction (p := fun s => w * s ∈ X)
      (fun i x _ hx => hw x ⟨i, hx⟩) (by simp)
      (fun x y hx hy => by rw [mul_add]; exact X.add_mem hx hy) s Submodule.mem_top
  rw [this]
  exact h𝒜.isGradedSubspace_leftTransporter (fun s hs => hs) hX

/-- (O2) for `S = A`: the right annihilator `{w | A w = 0}`. -/
theorem IsGrading.isGradedSubspace_rightAnnihilator (h𝒜 : IsGrading 𝒜) :
    IsGradedSubspace 𝒜 (rightTransporter Set.univ ⊥) := by
  have : rightTransporter (K := K) (Set.univ : Set A) ⊥ =
      rightTransporter {s | ∃ g, s ∈ 𝒜 g} ⊥ := by
    refine le_antisymm (fun w hw s _ => hw s trivial) fun w hw s _ => ?_
    exact h𝒜.isGradedSubspace_top.induction (p := fun s => s * w ∈ (⊥ : Submodule K A))
      (fun i x _ hx => hw x ⟨i, hx⟩) (by simp)
      (fun x y hx hy => by rw [add_mul]; exact Submodule.add_mem _ hx hy) s Submodule.mem_top
  rw [this]
  exact h𝒜.isGradedSubspace_rightTransporter (fun s hs => hs) (by simp [IsGradedSubspace])

/-- (O2) for `S = A`: the commutative centre `{w | w u = u w for all u}`. -/
theorem IsGrading.isGradedSubspace_center (h𝒜 : IsGrading 𝒜) :
    IsGradedSubspace 𝒜 (commutant K (Set.univ : Set A)) := by
  have : commutant K (Set.univ : Set A) = commutant K {s | ∃ g, s ∈ 𝒜 g} := by
    refine le_antisymm (fun w hw s _ => hw s trivial) fun w hw s _ => ?_
    exact h𝒜.isGradedSubspace_top.induction (p := fun s => w * s = s * w)
      (fun i x _ hx => hw x ⟨i, hx⟩) (by simp)
      (fun x y hx hy => by rw [mul_add, add_mul, hx, hy]) s Submodule.mem_top
  rw [this]
  exact h𝒜.isGradedSubspace_commutant fun s hs => hs

/-- (O3): if `∑ v_i` is homogeneous of degree `g` and the `v_i` are homogeneous of pairwise
distinct degrees `d i`, then `v_i = 0` whenever `d i ≠ g`. -/
theorem IsGrading.eq_zero_of_sum_mem (h𝒜 : IsGrading 𝒜) {κ : Type*} (s : Finset κ) (v : κ → A)
    (d : κ → ι) (hv : ∀ i ∈ s, v i ∈ 𝒜 (d i)) (hd : Set.InjOn d s) {g : ι}
    (h : ∑ i ∈ s, v i ∈ 𝒜 g) : ∀ i ∈ s, d i ≠ g → v i = 0 := by
  intro i hi hig
  have h₁ := h𝒜.component_of_mem_ne h (Ne.symm hig)
  rw [map_sum, Finset.sum_eq_single i, h𝒜.component_of_mem (hv i hi)] at h₁
  · exact h₁
  · intro j hj hji
    exact h𝒜.component_of_mem_ne (hv j hj) fun e => hji (hd hj hi e)
  · exact fun hn => absurd hi hn

/-- (O3), in particular: a nonzero element has at most one degree. -/
theorem IsGrading.degree_unique (h𝒜 : IsGrading 𝒜) {v : A} (hv : v ≠ 0) {g h : ι}
    (hg : v ∈ 𝒜 g) (hh : v ∈ 𝒜 h) : g = h := by
  by_contra hne
  exact hv ((h𝒜.component_of_mem hg).symm.trans (h𝒜.component_of_mem_ne hh (Ne.symm hne)))

end Observations

namespace Grading

variable {P : ZMod 2 → Submodule K A} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- (O4): the grading `φ⁻¹(Γ) : A = ⨁ g, φ⁻¹(A_g)`. -/
def pullback (Γ : Grading P G) (φ : A ≃ₐ[K] A) (hφ : φ ∈ superAut P) : Grading P G where
  comp g := (Γ.comp g).comap (φ : A →ₗ[K] A)
  isGrading := by
    let o := (Submodule.orderIsoMapComap φ.toLinearEquiv).symm
    refine ⟨?_, ?_, fun {g h x y} hx hy => ?_⟩
    · exact Γ.isGrading.indep.map_orderIso o
    · change ⨆ g, o (Γ.comp g) = ⊤
      rw [← o.map_iSup, Γ.isGrading.iSup_eq_top, o.map_top]
    · change φ (x * y) ∈ Γ.comp (g + h)
      rw [map_mul]
      exact Γ.isGrading.mul_mem hx hy
  parity g := by
    let o := (Submodule.orderIsoMapComap φ.toLinearEquiv).symm
    have hP : ∀ i, o (P i) = P i := fun i => Submodule.ext (hφ i)
    have h := o.monotone (Γ.parity g)
    rw [o.map_iSup] at h
    simp only [map_inf, hP] at h
    exact h

theorem Isomorphic.refl (Γ : Grading P G) : Γ.Isomorphic Γ :=
  ⟨1, one_mem _, fun g => Submodule.map_id (Γ.comp g)⟩

theorem Isomorphic.symm {Γ Γ' : Grading P G} (h : Γ.Isomorphic Γ') : Γ'.Isomorphic Γ := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨φ⁻¹, inv_mem hφ, fun g => ?_⟩
  rw [← h g]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change φ.symm (φ y) ∈ _
    rwa [φ.symm_apply_apply]
  · exact fun hx => ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩

theorem Isomorphic.trans {Γ Γ' Γ'' : Grading P G} (h : Γ.Isomorphic Γ') (h' : Γ'.Isomorphic Γ'') :
    Γ.Isomorphic Γ'' := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  refine ⟨ψ * φ, mul_mem hψ hφ, fun g => ?_⟩
  rw [← h' g, ← h g]
  exact Submodule.map_comp (φ : A →ₗ[K] A) (ψ : A →ₗ[K] A) (Γ.comp g)

/-- Isomorphic gradings are equivalent. -/
theorem Isomorphic.equivalent {Γ Γ' : Grading P G} (h : Γ.Isomorphic Γ') : Γ.Equivalent Γ' := by
  obtain ⟨φ, hφ, h⟩ := h
  have hsup : ∀ g, g ∈ Γ.support ↔ g ∈ Γ'.support := fun g => by
    change Γ.comp g ≠ ⊥ ↔ Γ'.comp g ≠ ⊥
    rw [← h g, not_iff_not]
    exact (map_eq_bot_iff (Submodule.orderIsoMapComap φ.toLinearEquiv)).symm
  exact ⟨φ, hφ, Equiv.subtypeEquivRight hsup, fun g => h g⟩

/-- (O4): `Γ` is isomorphic to `φ⁻¹(Γ)`. -/
theorem isomorphic_pullback (Γ : Grading P G) (φ : A ≃ₐ[K] A) (hφ : φ ∈ superAut P) :
    Γ.Isomorphic (Γ.pullback φ hφ) :=
  ⟨φ⁻¹, inv_mem hφ, fun g =>
    Submodule.map_equiv_eq_comap_symm φ.symm.toLinearEquiv (Γ.comp g)⟩

/-- (O4): `Γ` is equivalent to `φ⁻¹(Γ)`. -/
theorem equivalent_pullback (Γ : Grading P G) (φ : A ≃ₐ[K] A) (hφ : φ ∈ superAut P) :
    Γ.Equivalent (Γ.pullback φ hφ) := by
  have hsup : Γ.support = (Γ.pullback φ hφ).support := by
    ext g
    change Γ.comp g ≠ ⊥ ↔ (Γ.comp g).comap (φ.toLinearEquiv : A →ₗ[K] A) ≠ ⊥
    rw [not_iff_not]
    exact (map_eq_bot_iff (Submodule.orderIsoMapComap φ.toLinearEquiv).symm).symm
  refine ⟨φ⁻¹, inv_mem hφ, Equiv.subtypeEquivRight fun g => Set.ext_iff.1 hsup g, fun g => ?_⟩
  exact Submodule.map_equiv_eq_comap_symm φ.symm.toLinearEquiv (Γ.comp g)

/-- (O5): if all `e_i` are homogeneous, then `A_g = ⟨e_i | deg e_i = g⟩`. -/
theorem comp_eq_span {ι : Type*} (Γ : Grading P G) (e : Basis ι K A) (d : ι → G)
    (hd : ∀ i, e i ∈ Γ.comp (d i)) (g : G) :
    Γ.comp g = Submodule.span K (e '' {i | d i = g}) := by
  exact Γ.isGrading.eq_span e d hd g

theorem sameComponent_iff {ι : Type*} (Γ : Grading P G) (e : Basis ι K A) (d : ι → G)
    (hd : ∀ i, e i ∈ Γ.comp (d i)) (i j : ι) : Γ.SameComponent (e i) (e j) ↔ d i = d j := by
  constructor
  · rintro ⟨g, hi, hj⟩
    exact (Γ.isGrading.degree_unique (e.ne_zero i) (hd i) hi).trans
      (Γ.isGrading.degree_unique (e.ne_zero j) (hd j) hj).symm
  · exact fun h => ⟨d i, hd i, h ▸ hd j⟩

theorem mem_support_iff {ι : Type*} (Γ : Grading P G) (e : Basis ι K A) (d : ι → G)
    (hd : ∀ i, e i ∈ Γ.comp (d i)) (g : G) : g ∈ Γ.support ↔ ∃ i, d i = g := by
  constructor
  · intro hg
    by_contra! hcon
    refine hg ?_
    rw [Γ.comp_eq_span e d hd g, Submodule.span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    exact absurd hi (hcon i)
  · rintro ⟨i, rfl⟩ h
    exact e.ne_zero i ((Submodule.mem_bot K).1 (h ▸ hd i))

end Grading

namespace Grading

variable {P : ZMod 2 → Submodule K A} {G : Type*} [AddCommGroup G]

/-- The diagonal grading with `deg e_i = deg i`, that is, `A_g = ⟨e_i | deg i = g⟩`. It is a
grading as soon as every product `e_i e_j` lies in `A_{deg i + deg j}`. -/
noncomputable def ofBasis {ι : Type*} (e : Basis ι K A) (p : ι → ZMod 2)
    (he : ∀ i, e i ∈ P (p i)) (deg : ι → G)
    (hmul : ∀ i j, e i * e j ∈ Submodule.span K (e '' {k | deg k = deg i + deg j})) :
    Grading P G where
  comp g := Submodule.span K (e '' {i | deg i = g})
  isGrading := by
    refine ⟨iSupIndep_def.2 fun g => ?_, ?_, fun {g h x y} hx hy => ?_⟩
    · have hle : (⨆ (h : G) (_ : h ≠ g), Submodule.span K (e '' {i | deg i = h})) ≤
          Submodule.span K (e '' {i | deg i ≠ g}) := by
        refine iSup_le fun h => iSup_le fun hh => Submodule.span_mono (Set.image_mono ?_)
        intro i (hi : deg i = h)
        exact (hi ▸ hh : deg i ≠ g)
      refine Disjoint.mono_right hle (e.linearIndependent.disjoint_span_image ?_)
      exact Set.disjoint_left.2 fun i (hi : deg i = g) (hi' : deg i ≠ g) => hi' hi
    · rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem (deg i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
    · have : Submodule.map₂ (LinearMap.mul K A) (Submodule.span K (e '' {i | deg i = g}))
          (Submodule.span K (e '' {i | deg i = h})) ≤
          Submodule.span K (e '' {i | deg i = g + h}) := by
        rw [Submodule.map₂_span_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
        have := hmul i j
        rw [show deg i = g from hi, show deg j = h from hj] at this
        exact this
      exact this (Submodule.apply_mem_map₂ (LinearMap.mul K A) hx hy)
  parity g := by
    change Submodule.span K _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (p i) ⟨Submodule.subset_span ⟨i, hi, rfl⟩, he i⟩

theorem ofBasis_comp {ι : Type*} (e : Basis ι K A) (p : ι → ZMod 2)
    (he : ∀ i, e i ∈ P (p i)) (deg : ι → G)
    (hmul : ∀ i j, e i * e j ∈ Submodule.span K (e '' {k | deg k = deg i + deg j})) (g : G) :
    (ofBasis e p he deg hmul).comp g = Submodule.span K (e '' {i | deg i = g}) := rfl

end Grading

/-- (O6): a basis `e'` with the same structure constants as `e` defines an automorphism
`e_k ↦ e'_k`; it is an automorphism of the superalgebra if `|e'_k| = |e_k|` for all `k`. -/
theorem exists_aut_of_same_table {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P)
    {ι : Type*} (e e' : Basis ι K A)
    (h : ∀ i j k, e'.repr (e' i * e' j) k = e.repr (e i * e j) k)
    (p : ι → ZMod 2) (he : ∀ i, e i ∈ P (p i)) (he' : ∀ i, e' i ∈ P (p i)) :
    ∃ φ ∈ superAut P, ∀ i, φ (e i) = e' i := by
  let f : A ≃ₗ[K] A := e.equiv e' (Equiv.refl ι)
  have hf : ∀ i, f (e i) = e' i := fun i => by simp [f]
  have hrepr : ∀ x i, e'.repr (f x) i = e.repr x i := fun x i => by
    have : e'.repr.toLinearMap ∘ₗ f.toLinearMap = e.repr.toLinearMap :=
      e.ext fun i => by simp [hf]
    exact DFunLike.congr_fun (LinearMap.congr_fun this x) i
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    have : (LinearMap.mul K A).compr₂ f.toLinearMap =
        (LinearMap.mul K A).compl₁₂ f.toLinearMap f.toLinearMap := by
      refine e.ext fun i => e.ext fun j => e'.repr.injective (Finsupp.ext fun k => ?_)
      simp [hf, hrepr, h]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun this x) y
  refine ⟨{ f with map_mul' := hmul, map_smul' := f.map_smul }, fun i x => ?_, hf⟩
  change f x ∈ P i ↔ x ∈ P i
  rw [show f x ∈ P i ↔ f x ∈ Submodule.span K (e' '' {j | p j = i}) by
      rw [← hP.eq_span e' p he'], hP.eq_span e p he, e'.mem_span_image, e.mem_span_image]
  have : e'.repr (f x) = e.repr x := Finsupp.ext (hrepr x)
  rw [this]

/-- Lemma (g:lem:partition). Assume that `c_i(φ(e_i)) ≠ 0` for every automorphism `φ` and all `i`.
Then two diagonal gradings are equivalent iff they split the basis in the same way. -/
theorem Grading.equivalent_iff_same_partition {P : ZMod 2 → Submodule K A}
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {ι : Type*} (e : Basis ι K A)
    (hdiag : ∀ φ ∈ superAut P, ∀ i, e.repr (φ (e i)) i ≠ 0)
    (Γ : Grading P G) (Γ' : Grading P H) (hΓ : Γ.IsDiagonal e) (hΓ' : Γ'.IsDiagonal e) :
    Γ.Equivalent Γ' ↔ ∀ i j, Γ.SameComponent (e i) (e j) ↔ Γ'.SameComponent (e i) (e j) := by
  choose d hd using hΓ
  choose d' hd' using hΓ'
  simp only [Γ.sameComponent_iff e d hd, Γ'.sameComponent_iff e d' hd']
  constructor
  · rintro ⟨φ, hφ, σ, hσ⟩ i j
    have key : ∀ i (hi : d i ∈ Γ.support), d' i = σ ⟨d i, hi⟩ := by
      intro i hi
      have hm : φ (e i) ∈ Γ'.comp (σ ⟨d i, hi⟩) := by
        rw [← hσ]; exact Submodule.mem_map_of_mem (hd i)
      rw [Γ'.comp_eq_span e d' hd', e.mem_span_image] at hm
      exact hm (Finsupp.mem_support_iff.2 (hdiag φ hφ i))
    have hi := (Γ.mem_support_iff e d hd (d i)).2 ⟨i, rfl⟩
    have hj := (Γ.mem_support_iff e d hd (d j)).2 ⟨j, rfl⟩
    rw [key i hi, key j hj, Subtype.val_inj, σ.apply_eq_iff_eq, Subtype.mk.injEq]
  · intro h
    choose r hr using fun g : Γ.support => (Γ.mem_support_iff e d hd g).1 g.property
    let f : Γ.support → Γ'.support := fun g =>
      ⟨d' (r g), (Γ'.mem_support_iff e d' hd' _).2 ⟨r g, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have := (h (r a) (r b)).2 (congrArg Subtype.val hab)
        exact Subtype.ext ((hr a).symm.trans (this.trans (hr b)))
      · rintro ⟨g, hg⟩
        obtain ⟨i, rfl⟩ := (Γ'.mem_support_iff e d' hd' g).1 hg
        refine ⟨⟨d i, (Γ.mem_support_iff e d hd _).2 ⟨i, rfl⟩⟩, Subtype.ext ?_⟩
        exact (h _ _).1 (hr ⟨d i, (Γ.mem_support_iff e d hd _).2 ⟨i, rfl⟩⟩)
    refine ⟨1, one_mem _, Equiv.ofBijective f hf, fun g => ?_⟩
    change (Γ.comp g).map LinearMap.id = Γ'.comp (d' (r g))
    rw [Submodule.map_id, Γ.comp_eq_span e d hd, Γ'.comp_eq_span e d' hd']
    congr 2
    ext i
    change d i = g ↔ d' i = d' (r g)
    rw [← hr g]
    exact h i (r g)

end ZinbielGradings
