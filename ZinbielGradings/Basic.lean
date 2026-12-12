import Mathlib

/-!
# Zinbiel algebras and superalgebras

Basic definitions (Section 1). The parity of a superalgebra is a parameter
`P : ZMod 2 → Submodule K A`; an ordinary algebra is the case `P = trivialParity K A`.
-/

open Module

namespace ZinbielGradings

variable {K A B : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]

/-! ### Decompositions compatible with the product -/

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- The family `𝒜` is a grading of the algebra `A` by the additive group (or monoid) `ι`:
`A = ⨁ i, 𝒜 i` and `𝒜 i * 𝒜 j ⊆ 𝒜 (i + j)`. -/
structure IsGrading {ι : Type*} [Add ι] (𝒜 : ι → Submodule K A) : Prop where
  indep : iSupIndep 𝒜
  iSup_eq_top : ⨆ i, 𝒜 i = ⊤
  mul_mem : ∀ {i j x y}, x ∈ 𝒜 i → y ∈ 𝒜 j → x * y ∈ 𝒜 (i + j)

/-- A subspace `W` is graded with respect to the family `𝒜`: `W = ⨁ i, (W ∩ 𝒜 i)`. -/
def IsGradedSubspace {ι : Type*} (𝒜 : ι → Submodule K A) (W : Submodule K A) : Prop :=
  W ≤ ⨆ i, W ⊓ 𝒜 i

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Induction principle for graded subspaces: check homogeneous elements, zero and sums. -/
theorem IsGradedSubspace.induction {ι : Type*} {𝒜 : ι → Submodule K A} {W : Submodule K A}
    (hW : IsGradedSubspace 𝒜 W) {p : A → Prop} (h : ∀ i x, x ∈ W → x ∈ 𝒜 i → p x) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) : ∀ x ∈ W, p x := fun _ hx =>
  Submodule.iSup_induction (fun i => W ⊓ 𝒜 i) (motive := p) (hW hx)
    (fun i y hy => h i y hy.1 hy.2) h0 hadd

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem IsGrading.isGradedSubspace_top {ι : Type*} [Add ι] {𝒜 : ι → Submodule K A}
    (h𝒜 : IsGrading 𝒜) : IsGradedSubspace 𝒜 ⊤ := by
  simp only [IsGradedSubspace, top_inf_eq]
  exact h𝒜.iSup_eq_top.ge

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- If all vectors of a basis are homogeneous, every component is spanned by basis vectors. -/
theorem IsGrading.eq_span {ι κ : Type*} [Add ι] {𝒜 : ι → Submodule K A} (h𝒜 : IsGrading 𝒜)
    (b : Basis κ K A) (d : κ → ι) (hd : ∀ i, b i ∈ 𝒜 (d i)) (g : ι) :
    𝒜 g = Submodule.span K (b '' {i | d i = g}) := by
  set Q : ι → Submodule K A := fun g => Submodule.span K (b '' {i | d i = g}) with hQ
  have hle : ∀ g, Q g ≤ 𝒜 g := fun g => Submodule.span_le.2 <| by
    rintro _ ⟨i, hi, rfl⟩
    exact hi ▸ hd i
  have htop : (⊤ : Submodule K A) ≤ Q g ⊔ ⨆ j, ⨆ _ : j ≠ g, Q j := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : b i ∈ Q (d i) := Submodule.subset_span ⟨i, rfl, rfl⟩
    by_cases h : d i = g
    · exact Submodule.mem_sup_left (h ▸ hi)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (d i)
        (Submodule.mem_iSup_of_mem h hi))
  refine le_antisymm (fun x hx => ?_) (hle g)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := x)))
  have hz' : z ∈ 𝒜 g := by simpa using (𝒜 g).sub_mem hx (hle g hy)
  have hz'' : z ∈ ⨆ j, ⨆ _ : j ≠ g, 𝒜 j := (iSup₂_mono fun j _ => hle j) hz
  have : z = 0 := (Submodule.disjoint_def.1 (h𝒜.indep g)) z hz' hz''
  simpa [this] using hy

/-! ### Zinbiel algebras and superalgebras -/

/-- Definition (Section 1): the Zinbiel identity `(ab)c = a(bc) + a(cb)`. -/
def IsZinbiel (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  ∀ a b c : A, a * b * c = a * (b * c) + a * (c * b)

/-- The sign `(-1)^{|y||z|}`. -/
def koszulSign (i j : ZMod 2) : ℤ := if i = 1 ∧ j = 1 then -1 else 1

/-- A superalgebra: a `ZMod 2`-graded algebra; `P 0` is the even and `P 1` the odd part. -/
abbrev IsSuperalgebra (P : ZMod 2 → Submodule K A) : Prop := IsGrading P

/-- Definition (g:eq:superid): a superalgebra with
`(xy)z = x(yz) + (-1)^{|y||z|} x(zy)` for all homogeneous `x`, `y`, `z`. -/
structure IsZinbielSuperalgebra (P : ZMod 2 → Submodule K A) : Prop where
  isSuperalgebra : IsSuperalgebra P
  zinbiel : ∀ {i j k x y z}, x ∈ P i → y ∈ P j → z ∈ P k →
    x * y * z = x * (y * z) + koszulSign j k • (x * (z * y))

/-- The parity with zero odd part. -/
def trivialParity (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] :
    ZMod 2 → Submodule K A := fun i => if i = 0 then ⊤ else ⊥

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem isSuperalgebra_trivialParity : IsSuperalgebra (trivialParity K A) := by
  have hmem : ∀ x : A, x ∈ trivialParity K A 0 := fun x => by simp [trivialParity]
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hodd : ∀ x : A, x ∈ trivialParity K A 1 → x = 0 := fun x hx => by
    simpa [trivialParity] using hx
  refine ⟨?_, ?_, ?_⟩
  · refine (iSupIndep_pair (i := (0 : ZMod 2)) (j := 1) (by decide) h01).2 ?_
    simp [trivialParity]
  · exact top_le_iff.1 (le_trans (by simp [trivialParity]) (le_iSup (trivialParity K A) 0))
  · intro i j x y hx hy
    rcases h01 i with rfl | rfl
    · rcases h01 j with rfl | rfl
      · exact hmem _
      · rw [hodd y hy, mul_zero]; exact Submodule.zero_mem _
    · rw [hodd x hx, zero_mul]; exact Submodule.zero_mem _

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- A Zinbiel algebra is the same as a Zinbiel superalgebra with zero odd part. -/
theorem isZinbielSuperalgebra_trivialParity_iff :
    IsZinbielSuperalgebra (trivialParity K A) ↔ IsZinbiel A := by
  have hmem : ∀ x : A, x ∈ trivialParity K A 0 := fun x => by simp [trivialParity]
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hodd : ∀ x : A, x ∈ trivialParity K A 1 → x = 0 := fun x hx => by
    simpa [trivialParity] using hx
  constructor
  · intro h a b c
    simpa [koszulSign] using h.zinbiel (hmem a) (hmem b) (hmem c)
  · intro h
    refine ⟨isSuperalgebra_trivialParity, ?_⟩
    intro i j k x y z _ hy hz
    rcases h01 j with rfl | rfl
    · simpa [koszulSign] using h x y z
    · simp [hodd y hy]

/-- By trilinearity it is enough to check (g:eq:superid) on a homogeneous basis. -/
theorem isZinbielSuperalgebra_of_basis {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P)
    {ι : Type*} (b : Basis ι K A) (p : ι → ZMod 2) (hb : ∀ i, b i ∈ P (p i))
    (h : ∀ i j k, b i * b j * b k =
      b i * (b j * b k) + koszulSign (p j) (p k) • (b i * (b k * b j))) :
    IsZinbielSuperalgebra P := by
  refine ⟨hP, ?_⟩
  intro i j k x y z hx hy hz
  rw [hP.eq_span b p hb] at hx hy hz
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h₁ h₂ => simp only [add_mul, h₁, h₂, smul_add]; abel
  | smul c x _ h₁ => simp only [smul_mul_assoc, h₁, smul_add, smul_comm c]
  | mem x hx =>
  obtain ⟨i', rfl, rfl⟩ := hx
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂, smul_add]; abel
  | smul c y _ h₁ =>
    simp only [smul_mul_assoc, mul_smul_comm, h₁, smul_add, smul_comm c]
  | mem y hy =>
  obtain ⟨j', rfl, rfl⟩ := hy
  induction hz using Submodule.span_induction with
  | zero => simp
  | add z z' _ _ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂, smul_add]; abel
  | smul c z _ h₁ =>
    simp only [smul_mul_assoc, mul_smul_comm, h₁, smul_add, smul_comm c]
  | mem z hz =>
  obtain ⟨k', rfl, rfl⟩ := hz
  exact h i' j' k'

/-! ### The powers `Z^k` and (null-)filiform algebras -/

/-- The powers `Z^1 = Z`, `Z^{k+1} = Z Z^k` (and the junk value `Z^0 = Z`). -/
def leftPow (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] : ℕ → Submodule K A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => Submodule.map₂ (LinearMap.mul K A) ⊤ (leftPow K A (k + 1))

/-- Definition (Section 1): an `n`-dimensional null-filiform (super)algebra,
`dim Z^k = n + 1 - k` for `1 ≤ k ≤ n + 1`. -/
structure IsNullFiliform (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) : Prop where
  finite : FiniteDimensional K A
  finrank_eq : finrank K A = n
  finrank_leftPow : ∀ k, 1 ≤ k → k ≤ n + 1 → finrank K (leftPow K A k) = n + 1 - k

/-- Definition (Section 1): an `n`-dimensional filiform (super)algebra,
`dim Z^k = n - k` for `2 ≤ k ≤ n`. -/
structure IsFiliform (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) : Prop where
  finite : FiniteDimensional K A
  finrank_eq : finrank K A = n
  finrank_leftPow : ∀ k, 2 ≤ k → k ≤ n → finrank K (leftPow K A k) = n - k

/-- Lemma (g:lem:filtration), first part: every `Z^k` is a graded subspace. -/
theorem isGradedSubspace_leftPow {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    (k : ℕ) : IsGradedSubspace P (leftPow K A k) := by
  have hS := hP.isSuperalgebra
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 => exact hS.isGradedSubspace_top
  | 1 => exact hS.isGradedSubspace_top
  | k + 2 =>
    have hW := ih (k + 1) (by omega)
    change Submodule.map₂ _ _ _ ≤ _
    rw [Submodule.map₂_le]
    intro x _ y hy
    refine hS.isGradedSubspace_top.induction (p := fun x => LinearMap.mul K A x y ∈ _)
      (fun i x _ hxi => ?_) (by simp) (fun a b ha hb => ?_) x Submodule.mem_top
    · refine hW.induction (p := fun y => LinearMap.mul K A x y ∈ _)
        (fun j y hy hyj => ?_) (by simp) (fun a b ha hb => ?_) y hy
      · exact Submodule.mem_iSup_of_mem (i + j)
          ⟨Submodule.apply_mem_map₂ _ Submodule.mem_top hy, hS.mul_mem hxi hyj⟩
      · rw [map_add]; exact Submodule.add_mem _ ha hb
    · rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb

/-- Lemma (g:lem:filtration), second part: `Z^i Z^j ⊆ Z^{i+j}` for `i, j ≥ 1`. -/
theorem mul_mem_leftPow {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : A}
    (hx : x ∈ leftPow K A i) (hy : y ∈ leftPow K A j) : x * y ∈ leftPow K A (i + j) := by
  have hS := hP.isSuperalgebra
  have step : ∀ {k : ℕ} {a b : A}, 1 ≤ k → b ∈ leftPow K A k → a * b ∈ leftPow K A (k + 1) := by
    intro k a b hk hb
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact Submodule.apply_mem_map₂ (LinearMap.mul K A) Submodule.mem_top hb
  induction hn : i + j using Nat.strong_induction_on generalizing i j x y with
  | _ n ih =>
  subst hn
  obtain rfl | ⟨m, rfl⟩ : i = 1 ∨ ∃ m, i = m + 2 := by
    rcases i with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · rw [add_comm]; exact step hj hy
  · change x ∈ Submodule.map₂ _ _ _ at hx
    suffices h : Submodule.map₂ (LinearMap.mul K A) ⊤ (leftPow K A (m + 1)) ≤
        (leftPow K A (m + 2 + j)).comap (LinearMap.mulRight K y) from h hx
    refine Submodule.map₂_le.2 fun a _ w hw => ?_
    change a * w * y ∈ leftPow K A (m + 2 + j)
    refine hS.isGradedSubspace_top.induction
      (p := fun a => a * w * y ∈ leftPow K A (m + 2 + j))
      (fun p a _ hap => ?_) (by simp) (fun a b ha hb => ?_) a Submodule.mem_top
    swap
    · rw [add_mul, add_mul]; exact Submodule.add_mem _ ha hb
    refine (isGradedSubspace_leftPow hP (m + 1)).induction
      (p := fun w => a * w * y ∈ leftPow K A (m + 2 + j))
      (fun q w hw hwq => ?_) (by simp) (fun a b ha hb => ?_) w hw
    swap
    · rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb
    refine (isGradedSubspace_leftPow hP j).induction
      (p := fun y => a * w * y ∈ leftPow K A (m + 2 + j))
      (fun r y hy hyr => ?_) (by simp) (fun a b ha hb => ?_) y hy
    swap
    · rw [mul_add]; exact Submodule.add_mem _ ha hb
    rw [hP.zinbiel hap hwq hyr, show m + 2 + j = (m + 1 + j) + 1 by omega]
    have h₁ := ih (m + 1 + j) (by omega) (by omega) hj hw hy rfl
    have h₂ := ih (j + (m + 1)) (by omega) hj (by omega) hy hw rfl
    rw [add_comm j] at h₂
    exact Submodule.add_mem _ (step (by omega) h₁)
      (zsmul_mem (step (by omega) h₂) _)

/-! ### Isomorphisms and automorphisms -/

/-- Isomorphism of superalgebras: an isomorphism of algebras preserving the parity. -/
def SuperIsomorphic (P : ZMod 2 → Submodule K A) (P' : ZMod 2 → Submodule K B) : Prop :=
  ∃ φ : A ≃ₐ[K] B, ∀ i x, φ x ∈ P' i ↔ x ∈ P i

/-- The group `Aut(Z)` of automorphisms of the superalgebra `Z = (A, P)`. -/
def superAut (P : ZMod 2 → Submodule K A) : Subgroup (A ≃ₐ[K] A) where
  carrier := {φ | ∀ i x, φ x ∈ P i ↔ x ∈ P i}
  one_mem' _ _ := Iff.rfl
  mul_mem' {_ ψ} hφ hψ i x := (hφ i (ψ x)).trans (hψ i x)
  inv_mem' {φ} hφ i x := by
    have h := hφ i (φ⁻¹ x)
    have e : φ (φ⁻¹ x) = x := φ.apply_symm_apply x
    rw [e] at h
    exact h.symm

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- For an ordinary algebra `Aut` is the group of all algebra automorphisms. -/
theorem superAut_trivialParity : superAut (trivialParity K A) = ⊤ := by
  refine top_le_iff.1 fun φ _ i x => ?_
  by_cases h : i = 0 <;> simp [trivialParity, h]

end ZinbielGradings
