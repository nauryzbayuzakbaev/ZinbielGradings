import ZinbielGradings.Grading

/-!
# Tori, toral and cyclic gradings

Tori of `Aut(A)` are described without algebraic groups: a torus of rank `r` is the image of
`(Kˣ)^r` acting diagonally in some basis by integral characters (Section 1, before
g:def:equiv). A grading is toral if it is the common eigenspace decomposition of a set of
automorphisms contained in a torus, and cyclic if it is the eigenspace decomposition of one
automorphism.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

namespace Grading

variable {P : ZMod 2 → Submodule K A} {G H L : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup L]

/-- The homogeneous subspaces of `Γ` are exactly the common eigenspaces of the set `Q`. -/
def IsEigenDecomposition (Γ : Grading P G) (Q : Set (A ≃ₐ[K] A)) : Prop :=
  ∀ g ∈ Γ.support, ∃ χ : (A ≃ₐ[K] A) → K, ∀ v, v ∈ Γ.comp g ↔ ∀ q ∈ Q, q v = χ q • v

/-- A cyclic grading: the eigenspace decomposition of one automorphism. -/
def IsCyclic (Γ : Grading P G) : Prop := ∃ φ ∈ superAut P, Γ.IsEigenDecomposition {φ}

theorem mem_map_aut (φ : A ≃ₐ[K] A) (X : Submodule K A) (v : A) :
    v ∈ X.map (φ : A →ₗ[K] A) ↔ φ.symm v ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨φ.symm v, h, by simp⟩

theorem Equivalent.refl (Γ : Grading P G) : Γ.Equivalent Γ := by
  refine ⟨1, one_mem _, Equiv.refl _, fun g => ?_⟩
  ext v
  rw [mem_map_aut]
  rfl

theorem Equivalent.symm {Γ : Grading P G} {Γ' : Grading P H} (h : Γ.Equivalent Γ') :
    Γ'.Equivalent Γ := by
  obtain ⟨φ, hφ, σ, h⟩ := h
  refine ⟨φ⁻¹, inv_mem hφ, σ.symm, fun g => ?_⟩
  have h' := h (σ.symm g)
  rw [Equiv.apply_symm_apply] at h'
  ext v
  rw [← h', mem_map_aut, mem_map_aut]
  simp [AlgEquiv.aut_inv]

theorem Equivalent.trans {Γ : Grading P G} {Γ' : Grading P H} {Γ'' : Grading P L}
    (h : Γ.Equivalent Γ') (h' : Γ'.Equivalent Γ'') : Γ.Equivalent Γ'' := by
  obtain ⟨φ, hφ, σ, h⟩ := h
  obtain ⟨ψ, hψ, τ, h'⟩ := h'
  refine ⟨ψ * φ, mul_mem hψ hφ, σ.trans τ, fun g => ?_⟩
  ext v
  rw [Equiv.trans_apply, ← h' (σ g), ← h g, mem_map_aut, mem_map_aut, mem_map_aut]
  simp [AlgEquiv.aut_mul]

end Grading

/-- `S` is a torus of rank `r`: the image of `(Kˣ)^r` acting in some basis `b` by the
characters (integral weights) `χ i ∈ ℤ^r`. -/
def IsTorus (P : ZMod 2 → Submodule K A) (S : Subgroup (A ≃ₐ[K] A)) : Prop :=
  S ≤ superAut P ∧ ∃ (r m : ℕ) (b : Basis (Fin m) K A) (χ : Fin m → Fin r → ℤ),
    (∀ z : Fin r → Kˣ, ∃ φ ∈ S, ∀ i, φ (b i) = ((∏ j, z j ^ χ i j : Kˣ) : K) • b i) ∧
    (∀ φ ∈ S, ∃ z : Fin r → Kˣ, ∀ i, φ (b i) = ((∏ j, z j ^ χ i j : Kˣ) : K) • b i)

/-- A maximal torus. -/
def IsMaximalTorus (P : ZMod 2 → Submodule K A) (T : Subgroup (A ≃ₐ[K] A)) : Prop :=
  IsTorus P T ∧ ∀ S, IsTorus P S → T ≤ S → S = T

/-- A toral grading: the common eigenspace decomposition of a set of automorphisms contained in a
torus. -/
def Grading.IsToral {P : ZMod 2 → Submodule K A} {G : Type*} [AddCommGroup G]
    (Γ : Grading P G) : Prop :=
  ∃ S : Subgroup (A ≃ₐ[K] A), IsTorus P S ∧ ∃ Q ⊆ (S : Set (A ≃ₐ[K] A)), Γ.IsEigenDecomposition Q

/-- The elements of a torus commute. -/
theorem IsTorus.commute {P : ZMod 2 → Submodule K A} {S : Subgroup (A ≃ₐ[K] A)}
    (hS : IsTorus P S) {φ ψ : A ≃ₐ[K] A} (hφ : φ ∈ S) (hψ : ψ ∈ S) : φ * ψ = ψ * φ := by
  obtain ⟨-, r, m, b, χ, -, h⟩ := hS
  obtain ⟨z, hz⟩ := h φ hφ
  obtain ⟨w, hw⟩ := h ψ hψ
  refine AlgEquiv.toLinearMap_injective (b.ext fun i => ?_)
  simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.mul_apply, hz, hw, map_smul, smul_smul, mul_comm]

/-- A grading equivalent to a toral grading is toral. -/
theorem Grading.IsToral.of_equivalent {P : ZMod 2 → Submodule K A} {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {Γ : Grading P G} {Γ' : Grading P H}
    (h : Γ.Equivalent Γ') (h' : Γ'.IsToral) : Γ.IsToral := by
  obtain ⟨φ, hφ, σ, hσ⟩ := h
  obtain ⟨S, ⟨hSP, r, m, b, χ, h₁, h₂⟩, Q, hQS, hQ⟩ := h'
  have hconj : ∀ s : A ≃ₐ[K] A, ∀ x, (φ⁻¹ * s * φ) (φ⁻¹ x) = φ⁻¹ (s x) := fun s x => by
    simp [AlgEquiv.mul_apply]
  let c : (A ≃ₐ[K] A) →* (A ≃ₐ[K] A) := (MulAut.conj φ⁻¹).toMonoidHom
  have hc : ∀ s, c s = φ⁻¹ * s * φ := fun s => by simp [c]
  refine ⟨S.map c, ⟨?_, r, m, b.map φ.symm.toLinearEquiv, χ, fun z => ?_, ?_⟩,
    c '' Q, fun q hq => ?_, fun g hg => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [hc]
    exact mul_mem (mul_mem (inv_mem hφ) (hSP hs)) hφ
  · obtain ⟨s, hs, hs'⟩ := h₁ z
    refine ⟨c s, ⟨s, hs, rfl⟩, fun i => ?_⟩
    simp only [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, hc]
    rw [← AlgEquiv.aut_inv, hconj, hs', map_smul]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz⟩ := h₂ s hs
    refine ⟨z, fun i => ?_⟩
    simp only [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, hc]
    rw [← AlgEquiv.aut_inv, hconj, hz, map_smul]
  · obtain ⟨s, hs, rfl⟩ := hq
    exact ⟨s, hQS hs, rfl⟩
  · obtain ⟨χ', hχ'⟩ := hQ _ (σ ⟨g, hg⟩).property
    refine ⟨fun q => χ' (φ * q * φ⁻¹), fun v => ?_⟩
    have hv : v ∈ Γ.comp g ↔ φ v ∈ Γ'.comp (σ ⟨g, hg⟩) := by
      rw [← hσ ⟨g, hg⟩, mem_map_aut]
      simp
    rw [hv, hχ']
    constructor
    · rintro hv _ ⟨q, hq, rfl⟩
      have e : φ * (φ⁻¹ * q * φ) * φ⁻¹ = q := by group
      change (c q) v = χ' (φ * c q * φ⁻¹) • v
      rw [hc, e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hv q hq, map_smul]
      simp [AlgEquiv.aut_inv]
    · intro hv q hq
      have e : φ * (φ⁻¹ * q * φ) * φ⁻¹ = q := by group
      have h := hv (c q) ⟨q, hq, rfl⟩
      simp only [hc, e] at h
      have h2 := congrArg φ h
      rw [map_smul, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
      simpa [AlgEquiv.aut_inv] using h2

/-! ### Eigenspace decompositions and diagonal gradings -/

theorem repr_of_diagonal {ι : Type*} (b : Basis ι K A) {φ : A ≃ₐ[K] A} {c : ι → K}
    (h : ∀ i, φ (b i) = c i • b i) (v : A) (k : ι) : b.repr (φ v) k = c k * b.repr v k := by
  have : (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) ∘ₗ φ.toLinearMap =
      c k • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun i => ?_
    by_cases hik : i = k
    · subst hik; simp [h]
    · simp [h, hik]
  exact LinearMap.congr_fun this v

namespace Grading

variable {P : ZMod 2 → Submodule K A} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A diagonal grading is the common eigenspace decomposition of a set `Q` of diagonal
automorphisms iff two basis vectors have the same degree exactly when they have the same
eigenvalues. -/
theorem isEigenDecomposition_iff {ι : Type*} (Γ : Grading P G) (e : Basis ι K A) (d : ι → G)
    (hd : ∀ i, e i ∈ Γ.comp (d i)) {Q : Set (A ≃ₐ[K] A)} {c : (A ≃ₐ[K] A) → ι → K}
    (hc : ∀ q ∈ Q, ∀ i, q (e i) = c q i • e i) :
    Γ.IsEigenDecomposition Q ↔ ∀ i j, d i = d j ↔ ∀ q ∈ Q, c q i = c q j := by
  constructor
  · intro h i j
    obtain ⟨χ, hχ⟩ := h (d i) ((Γ.mem_support_iff e d hd _).2 ⟨i, rfl⟩)
    have key : ∀ q ∈ Q, c q i = χ q := fun q hq => by
      have := (hχ (e i)).1 (hd i) q hq
      rw [hc q hq] at this
      exact smul_left_injective K (e.ne_zero i) this
    constructor
    · intro hij q hq
      have := (hχ (e j)).1 (hij ▸ hd j) q hq
      rw [hc q hq] at this
      rw [key q hq]
      exact (smul_left_injective K (e.ne_zero j) this).symm
    · intro hq
      have : e j ∈ Γ.comp (d i) := (hχ (e j)).2 fun q hqQ => by
        rw [hc q hqQ, ← hq q hqQ, key q hqQ]
      exact Γ.isGrading.degree_unique (e.ne_zero j) this (hd j)
  · intro h g hg
    obtain ⟨i, rfl⟩ := (Γ.mem_support_iff e d hd g).1 hg
    refine ⟨fun q => c q i, fun v => ?_⟩
    rw [Γ.comp_eq_span e d hd, e.mem_span_image]
    constructor
    · intro hv q hq
      refine e.repr.injective (Finsupp.ext fun k => ?_)
      rw [repr_of_diagonal e (hc q hq), map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hk : e.repr v k = 0
      · simp [hk]
      · rw [(h k i).1 (hv (Finsupp.mem_support_iff.2 hk)) q hq]
    · intro hv k hk
      refine (h k i).2 fun q hq => ?_
      have := congrArg (fun w => e.repr w k) (hv q hq)
      simp only [repr_of_diagonal e (hc q hq), map_smul, Finsupp.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hk) this

/-- A common eigenvector of `Q` is homogeneous in the eigenspace decomposition of `Q`. -/
theorem IsEigenDecomposition.exists_mem {Γ : Grading P G} {Q : Set (A ≃ₐ[K] A)}
    (h : Γ.IsEigenDecomposition Q) {v : A} (hv0 : v ≠ 0) {μ : (A ≃ₐ[K] A) → K}
    (hv : ∀ q ∈ Q, q v = μ q • v) : ∃ g ∈ Γ.support, v ∈ Γ.comp g := by
  have hcomm : ∀ q ∈ Q, ∀ g w, Γ.isGrading.component g (q w) = q (Γ.isGrading.component g w) := by
    intro q hq g w
    refine Γ.isGrading.isGradedSubspace_top.induction
      (p := fun w => Γ.isGrading.component g (q w) = q (Γ.isGrading.component g w))
      (fun i x _ hx => ?_) (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) w
      Submodule.mem_top
    have hqx : q x ∈ Γ.comp i := by
      by_cases hi : i ∈ Γ.support
      · obtain ⟨χ, hχ⟩ := h i hi
        rw [(hχ x).1 hx q hq]
        exact Submodule.smul_mem _ _ hx
      · have hb : Γ.comp i = ⊥ := not_not.1 hi
        rw [hb, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _
    by_cases hig : i = g
    · subst hig
      rw [Γ.isGrading.component_of_mem hqx, Γ.isGrading.component_of_mem hx]
    · rw [Γ.isGrading.component_of_mem_ne hqx hig, Γ.isGrading.component_of_mem_ne hx hig,
        map_zero]
  obtain ⟨g, hg⟩ : ∃ g, Γ.isGrading.component g v ≠ 0 := by
    by_contra! hcon
    obtain ⟨s, -, hs⟩ := Γ.isGrading.exists_finset_sum_component v
    exact hv0 (by rw [← hs]; exact Finset.sum_eq_zero fun i _ => hcon i)
  have hgm := Γ.isGrading.component_mem g v
  have hgs : g ∈ Γ.support := fun hb => hg (by rwa [hb, Submodule.mem_bot] at hgm)
  obtain ⟨χ, hχ⟩ := h g hgs
  refine ⟨g, hgs, (hχ v).2 fun q hq => ?_⟩
  have h1 := (hχ _).1 hgm q hq
  rw [← hcomm q hq, hv q hq, map_smul] at h1
  rw [hv q hq, smul_left_injective K hg h1]

/-- The eigenspace decompositions are preserved by equivalence. -/
theorem IsEigenDecomposition.of_equivalent {Γ : Grading P G} {Γ' : Grading P H}
    {Q : Set (A ≃ₐ[K] A)} {φ : A ≃ₐ[K] A} {σ : Γ.support ≃ Γ'.support}
    (hσ : ∀ g : Γ.support, (Γ.comp g).map (φ : A →ₗ[K] A) = Γ'.comp (σ g))
    (h : Γ'.IsEigenDecomposition Q) :
    Γ.IsEigenDecomposition ((fun q => φ⁻¹ * q * φ) '' Q) := by
  intro g hg
  obtain ⟨χ, hχ⟩ := h _ (σ ⟨g, hg⟩).property
  refine ⟨fun q => χ (φ * q * φ⁻¹), fun v => ?_⟩
  have hv : v ∈ Γ.comp g ↔ φ v ∈ Γ'.comp (σ ⟨g, hg⟩) := by
    rw [← hσ ⟨g, hg⟩, mem_map_aut]
    simp
  rw [hv, hχ, Set.forall_mem_image]
  refine forall₂_congr fun q _ => ?_
  have e : φ * (φ⁻¹ * q * φ) * φ⁻¹ = q := by group
  beta_reduce
  rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, φ.symm_apply_eq, map_smul]

/-- A grading equivalent to a cyclic grading is cyclic. -/
theorem IsCyclic.of_equivalent {Γ : Grading P G} {Γ' : Grading P H} (h : Γ.Equivalent Γ')
    (h' : Γ'.IsCyclic) : Γ.IsCyclic := by
  obtain ⟨φ, hφ, σ, hσ⟩ := h
  obtain ⟨ψ, hψ, hQ⟩ := h'
  refine ⟨φ⁻¹ * ψ * φ, mul_mem (mul_mem (inv_mem hφ) hψ) hφ, ?_⟩
  simpa using hQ.of_equivalent hσ

end Grading

/-! ### The weight decomposition of a torus -/

/-- The weight spaces of a torus form a grading by a free abelian group `ℤ^r`. -/
theorem IsTorus.exists_weight_grading [CharZero K] {P : ZMod 2 → Submodule K A}
    (hP : IsSuperalgebra P) {S : Subgroup (A ≃ₐ[K] A)} (hS : IsTorus P S) :
    ∃ (r : ℕ) (Γ : Grading P (Fin r → ℤ)), Γ.IsEigenDecomposition (S : Set (A ≃ₐ[K] A)) := by
  classical
  obtain ⟨hSP, r, m, b, χ, h₁, h₂⟩ := hS
  let two : Kˣ := Units.mk0 2 two_ne_zero
  have hprod : ∀ (l : Fin r) (w : Fin r → ℤ),
      ((∏ j, (Pi.mulSingle l two : Fin r → Kˣ) j ^ w j : Kˣ) : K) = (2 : K) ^ w l := by
    intro l w
    rw [Finset.prod_eq_single l (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, one_zpow])
      (by simp), Pi.mulSingle_eq_same, Units.val_zpow_eq_zpow_val]
    rfl
  have hinj : ∀ a c : ℤ, (2 : K) ^ a = (2 : K) ^ c → a = c := by
    intro a c h
    have h' : (((2 : ℚ) ^ a : ℚ) : K) = (((2 : ℚ) ^ c : ℚ) : K) := by push_cast; exact h
    exact zpow_right_injective₀ (by norm_num) (by norm_num) (Rat.cast_injective h')
  have hmul : ∀ i j, b i * b j ∈ Submodule.span K (b '' {k | χ k = χ i + χ j}) := by
    intro i j
    rw [b.mem_span_image]
    intro k hk
    have hk0 := Finsupp.mem_support_iff.1 hk
    funext l
    obtain ⟨φ, -, hφ⟩ := h₁ (Pi.mulSingle l two)
    simp only [hprod] at hφ
    have e := repr_of_diagonal b hφ (b i * b j) k
    rw [map_mul, hφ, hφ, smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ← zpow_add₀ two_ne_zero] at e
    exact (hinj _ _ (mul_right_cancel₀ hk0 e)).symm
  let Δ : Grading (trivialParity K A) (Fin r → ℤ) :=
    Grading.ofBasis b (fun _ => 0) (fun i => by simp [trivialParity]) χ hmul
  have hΔb : ∀ i, b i ∈ Δ.comp (χ i) := fun i => Submodule.subset_span ⟨i, rfl, rfl⟩
  choose! z hz using h₂
  have hΔ : Δ.IsEigenDecomposition (S : Set (A ≃ₐ[K] A)) := by
    refine (Δ.isEigenDecomposition_iff b χ hΔb hz).2 fun i j => ⟨fun h q _ => by simp only [h],
      fun h => funext fun l => ?_⟩
    obtain ⟨φ, hφS, hφ⟩ := h₁ (Pi.mulSingle l two)
    simp only [hprod] at hφ
    have e : ∀ i, ((∏ j, z φ j ^ χ i j : Kˣ) : K) = (2 : K) ^ χ i l := fun i =>
      smul_left_injective K (b.ne_zero i) ((hz φ hφS i).symm.trans (hφ i))
    have := h φ hφS
    simp only [e] at this
    exact hinj _ _ this
  refine ⟨r, ⟨Δ.comp, Δ.isGrading, fun g => ?_⟩, hΔ⟩
  by_cases hg : g ∈ Δ.support
  · obtain ⟨c, hc⟩ := hΔ g hg
    refine (hP.isGradedSubspace_iff _).2 fun v hv i => (hc _).2 fun q hq => ?_
    have hcomm : hP.component i (q v) = q (hP.component i v) := by
      refine hP.isGradedSubspace_top.induction
        (p := fun w => hP.component i (q w) = q (hP.component i w))
        (fun j x _ hx => ?_) (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) v
        Submodule.mem_top
      have hqx : q x ∈ P j := (hSP hq j x).2 hx
      by_cases hij : j = i
      · subst hij
        rw [hP.component_of_mem hqx, hP.component_of_mem hx]
      · rw [hP.component_of_mem_ne hqx hij, hP.component_of_mem_ne hx hij, map_zero]
    rw [← hcomm, (hc v).1 hv q hq, map_smul]
  · have hb : Δ.comp g = ⊥ := not_not.1 hg
    rw [hb]
    simp [IsGradedSubspace]

/-- Every toral grading is a coarsening of a grading by a free abelian group `ℤ^r`. -/
theorem Grading.IsToral.exists_free_refinement [CharZero K] {P : ZMod 2 → Submodule K A}
    (hP : IsSuperalgebra P) {G : Type*} [AddCommGroup G] {Γ : Grading P G} (h : Γ.IsToral) :
    ∃ (r : ℕ) (Δ : Grading P (Fin r → ℤ)), ∀ w, ∃ g, Δ.comp w ≤ Γ.comp g := by
  obtain ⟨S, hS, Q, hQS, hQ⟩ := h
  obtain ⟨r, Δ, hΔ⟩ := hS.exists_weight_grading hP
  refine ⟨r, Δ, fun w => ?_⟩
  by_cases hw : w ∈ Δ.support
  · obtain ⟨c, hc⟩ := hΔ w hw
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hw
    have hvQ : ∀ q ∈ Q, q v = c q • v := fun q hq => (hc v).1 hv q (hQS hq)
    obtain ⟨g, hg, hvg⟩ := hQ.exists_mem hv0 hvQ
    obtain ⟨c', hc'⟩ := hQ g hg
    refine ⟨g, fun u hu => (hc' u).2 fun q hq => ?_⟩
    have : c q = c' q := smul_left_injective K hv0
      ((hvQ q hq).symm.trans ((hc' v).1 hvg q hq))
    rw [← this]
    exact (hc u).1 hu q (hQS hq)
  · have hb : Δ.comp w = ⊥ := not_not.1 hw
    exact ⟨0, by rw [hb]; exact bot_le⟩

/-- A torus containing `T` is commutative, so it lies in the normalizer of `T`. -/
theorem IsTorus.le_normalizer {P : ZMod 2 → Submodule K A} {S T : Subgroup (A ≃ₐ[K] A)}
    (hS : IsTorus P S) (hTS : T ≤ S) :
    S ≤ Subgroup.normalizer (T : Set (A ≃ₐ[K] A)) := by
  intro s hs
  refine Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [hS.commute hs (hTS hh), mul_inv_cancel_right]
    exact hh
  · have e : h = s⁻¹ * (s * h * s⁻¹) * s := by group
    rw [e, hS.commute (inv_mem hs) (hTS hh), inv_mul_cancel_right]
    exact hh

end ZinbielGradings
