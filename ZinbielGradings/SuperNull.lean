import ZinbielGradings.NullFiliform

/-!
# Null-filiform Zinbiel superalgebras (Section 4)

The superalgebra `NF^s_n` (g:def:nfs): it is a null-filiform Zinbiel superalgebra and the only one
with a nonzero odd part (g:thm:superclass); its automorphisms (g:prop:superaut) and maximal torus
(g:lem:superNT); the classification of its gradings by abelian groups (g:lem:superhom,
g:thm:supergrad), the gradings refining the parity (g:cor:parity) and the example `NF^s_5`.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

/-! ### Superalgebras given by tables -/

namespace Table

variable {K : Type*} [Field K] {n : ℕ} (T : Table K n)

/-- If every nonzero structure constant `γ i j k` has `|e_k| = |e_i| + |e_j|`, then the parities
of the basis vectors make `T.Alg` a superalgebra. -/
theorem isSuperalgebra_parity (h : ∀ i j k, T.γ i j k ≠ 0 → T.par k = T.par i + T.par j) :
    IsSuperalgebra T.parity := by
  have he : ∀ i, T.e i = (Pi.single i 1 : Fin n → K) := fun i => Pi.basisFun_apply K (Fin n) i
  have hmul : ∀ i j, T.e i * T.e j ∈
      Submodule.span K (T.e '' {k | T.par k = T.par i + T.par j}) := by
    intro i j
    rw [← T.parity_eq_span]
    change ∀ k, T.par k ≠ T.par i + T.par j → (T.e i * T.e j) k = 0
    intro k hk
    have : (T.e i * T.e j) k = T.γ i j k := by
      rw [mul_apply]
      simp [he, Pi.single_apply]
    rw [this]
    by_contra h0
    exact hk (h i j k h0)
  have hP : T.parity = fun g => Submodule.span K (T.e '' {i | T.par i = g}) :=
    funext T.parity_eq_span
  rw [hP]
  exact (Grading.ofBasis (P := trivialParity K T.Alg) T.e (fun _ => 0)
    (fun _ => by simp [trivialParity]) T.par hmul).isGrading

end Table

section General

variable {K A B : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]

/-- (O6) for two superalgebras: bases with the same structure constants and parities define an
isomorphism of superalgebras `e_k ↦ e'_k`. -/
theorem exists_superIso_of_same_table {P : ZMod 2 → Submodule K A} {Q : ZMod 2 → Submodule K B}
    (hP : IsSuperalgebra P) (hQ : IsSuperalgebra Q) {ι : Type*} (e : Basis ι K A)
    (e' : Basis ι K B) (h : ∀ i j k, e'.repr (e' i * e' j) k = e.repr (e i * e j) k)
    (p : ι → ZMod 2) (he : ∀ i, e i ∈ P (p i)) (he' : ∀ i, e' i ∈ Q (p i)) :
    ∃ φ : A ≃ₐ[K] B, (∀ i x, φ x ∈ Q i ↔ x ∈ P i) ∧ ∀ i, φ (e i) = e' i := by
  let f : A ≃ₗ[K] B := e.equiv e' (Equiv.refl ι)
  have hf : ∀ i, f (e i) = e' i := fun i => by simp [f]
  have hrepr : ∀ x i, e'.repr (f x) i = e.repr x i := fun x i => by
    have : e'.repr.toLinearMap ∘ₗ f.toLinearMap = e.repr.toLinearMap :=
      e.ext fun i => by simp [hf]
    exact DFunLike.congr_fun (LinearMap.congr_fun this x) i
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    have : (LinearMap.mul K A).compr₂ f.toLinearMap =
        (LinearMap.mul K B).compl₁₂ f.toLinearMap f.toLinearMap := by
      refine e.ext fun i => e.ext fun j => e'.repr.injective (Finsupp.ext fun k => ?_)
      simp [hf, hrepr, h]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun this x) y
  refine ⟨{ f with map_mul' := hmul, map_smul' := f.map_smul }, fun i x => ?_, hf⟩
  change f x ∈ Q i ↔ x ∈ P i
  rw [show f x ∈ Q i ↔ f x ∈ Submodule.span K (e' '' {j | p j = i}) by
      rw [← hQ.eq_span e' p he'], hP.eq_span e p he, e'.mem_span_image, e.mem_span_image]
  have : e'.repr (f x) = e.repr x := Finsupp.ext (hrepr x)
  rw [this]

/-- Refining the parity is invariant under equivalence. -/
theorem Grading.RefinesParity.of_equivalent {P : ZMod 2 → Submodule K A} {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {Γ : Grading P G} {Γ' : Grading P H}
    (h : Γ.Equivalent Γ') (h' : Γ'.RefinesParity) : Γ.RefinesParity := by
  intro g
  by_cases hg : g ∈ Γ.support
  · obtain ⟨φ, hφ, σ, hσ⟩ := h
    obtain ⟨i, hi⟩ := h' (σ ⟨g, hg⟩)
    refine ⟨i, fun v hv => ?_⟩
    have hv' : φ v ∈ Γ'.comp (σ ⟨g, hg⟩) := by
      rw [← hσ]
      exact Submodule.mem_map_of_mem (f := (φ : A →ₗ[K] A)) hv
    exact (hφ i v).1 (hi hv')
  · refine ⟨0, ?_⟩
    have : Γ.comp g = ⊥ := by simpa [Grading.support] using hg
    rw [this]
    exact bot_le

/-- Automorphisms commute with `ℓ_k`. -/
theorem map_lpow (f : A ≃ₐ[K] A) (x : A) : ∀ k, f (lpow x k) = lpow (f x) k
  | 0 => map_zero f
  | 1 => rfl
  | k + 2 => by
    change f (x * lpow x (k + 1)) = f x * lpow (f x) (k + 1)
    rw [map_mul, map_lpow f x (k + 1)]

/-- `ℓ_k(c x) = c^k ℓ_k(x)`. -/
theorem lpow_smul (c : K) (x : A) : ∀ k, lpow (c • x) k = c ^ k • lpow x k
  | 0 => by simp [lpow]
  | 1 => by simp [lpow]
  | k + 2 => by
    change c • x * lpow (c • x) (k + 1) = c ^ (k + 2) • (x * lpow x (k + 1))
    rw [lpow_smul c x (k + 1), smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

theorem leftPow_succ {k : ℕ} (hk : 1 ≤ k) :
    leftPow K A (k + 1) = Submodule.map₂ (LinearMap.mul K A) ⊤ (leftPow K A k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

theorem leftPow_succ_le {k : ℕ} (hk : 1 ≤ k) : leftPow K A (k + 1) ≤ leftPow K A k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_top
  | succ k hk ih =>
    rw [leftPow_succ (K := K) (A := A) (k := k + 1) (by omega)]
    conv_rhs => rw [leftPow_succ hk]
    exact Submodule.map₂_le_map₂_right ih

theorem leftPow_anti {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) : leftPow K A m ≤ leftPow K A k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (leftPow_succ_le (by omega)).trans ih

theorem lpow_mem_leftPow (u : A) {k : ℕ} (hk : 1 ≤ k) : lpow u k ∈ leftPow K A k := by
  induction k, hk using Nat.le_induction with
  | base => exact Submodule.mem_top
  | succ k hk ih =>
    rw [lpow_succ u hk, leftPow_succ hk]
    exact Submodule.apply_mem_map₂ _ Submodule.mem_top ih

end General

/-! ### The structure constants `c(i, j)` -/

theorem cNFs_one (j : ℕ) : cNFs 1 j = 1 := by
  simp [cNFs]

theorem cNFs_odd_even' (k l : ℕ) (hl : 1 ≤ l) : cNFs (2 * k + 1) (2 * l) = (k + l).choose l := by
  rw [cNFs_odd_even k l hl, Nat.choose_symm_add]

theorem choose_mul_choose_three (x b c : ℕ) :
    (x + b).choose b * (x + b + c).choose c = (x + b + c).choose (b + c) * (b + c).choose b := by
  have h := Nat.choose_mul (n := x + b + c) (k := b + c) (s := c) (by omega)
  rw [show x + b + c - c = x + b by omega, show b + c - c = b by omega] at h
  have e : (b + c).choose b = (b + c).choose c := Nat.choose_symm_add
  rw [e, h, mul_comm]

theorem choose_pascal_two {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (b + c - 1).choose c + (c + b - 1).choose b = (b + c).choose b := by
  obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [show b + 1 + c - 1 = b + c by omega, show c + (b + 1) - 1 = b + c by omega,
    show b + 1 + c = b + c + 1 by omega, Nat.choose_succ_succ', Nat.choose_symm_add]

theorem choose_key (x b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (x + b).choose b * (x + b + c).choose c =
      ((b + c - 1).choose c + (c + b - 1).choose b) * (x + b + c).choose (b + c) := by
  rw [choose_pascal_two hb hc, choose_mul_choose_three, mul_comm]

/-- The identity behind the Zinbiel superidentity in `NF^s_n`, when `j` and `k` are not both
odd: `c(i,j) c(i+j,k) = (c(j,k) + c(k,j)) c(i,j+k)`. -/
theorem cNFs_superid {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : ¬ (j % 2 = 1 ∧ k % 2 = 1)) :
    cNFs i j * cNFs (i + j) k = (cNFs j k + cNFs k j) * cNFs i (j + k) := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · -- even, even, even
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (x + 1) + 2 * b = 2 * (x + 1 + b) by ring, show 2 * b + 2 * c = 2 * (b + c) by ring,
      cNFs_even_even _ _ (by omega) (by omega), cNFs_even_even _ _ (by omega) (by omega),
      cNFs_even_even _ _ (by omega) (by omega), cNFs_even_even _ _ (by omega) (by omega),
      cNFs_even_even _ _ (by omega) (by omega),
      show x + 1 + b - 1 = x + b by omega, show x + 1 + b + c - 1 = x + b + c by omega,
      show x + 1 + (b + c) - 1 = x + b + c by omega]
    exact choose_key x b c (by omega) (by omega)
  · -- even, even, odd
    rw [show 2 * a + 2 * b = 2 * (a + b) by ring, show 2 * b + (2 * c + 1) = 2 * (b + c) + 1 by ring,
      cNFs_even_odd (a + b) c (by omega), cNFs_even_odd a (b + c) (by omega), mul_zero, mul_zero]
  · -- even, odd, even
    rw [show 2 * b + 1 + 2 * c = 2 * (b + c) + 1 by ring, cNFs_even_odd a b (by omega),
      cNFs_even_odd a (b + c) (by omega), zero_mul, mul_zero]
  · exact absurd ⟨by omega, by omega⟩ hjk
  · -- odd, even, even
    rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring, show 2 * b + 2 * c = 2 * (b + c) by ring,
      cNFs_odd_even' _ _ (by omega), cNFs_odd_even' _ _ (by omega),
      cNFs_even_even _ _ (by omega) (by omega), cNFs_even_even _ _ (by omega) (by omega),
      cNFs_odd_even' _ _ (by omega), show a + (b + c) = a + b + c by ring]
    exact choose_key a b c (by omega) (by omega)
  · -- odd, even, odd
    rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring,
      show 2 * b + (2 * c + 1) = 2 * (b + c) + 1 by ring,
      cNFs_odd_even' _ _ (by omega), cNFs_odd_odd, cNFs_even_odd _ _ (by omega),
      cNFs_odd_even' _ _ (by omega), cNFs_odd_odd, zero_add, show a + (b + c) = a + b + c by ring,
      show c + b = b + c by ring, choose_mul_choose_three, mul_comm]
  · -- odd, odd, even
    rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring,
      show 2 * b + 1 + 2 * c = 2 * (b + c) + 1 by ring,
      cNFs_odd_odd, cNFs_even_even _ _ (by omega) (by omega), cNFs_odd_even' _ _ (by omega),
      cNFs_even_odd _ _ (by omega), cNFs_odd_odd, add_zero, show a + b + 1 + c - 1 = a + b + c by omega,
      show a + (b + c) = a + b + c by ring, choose_mul_choose_three, mul_comm]
    rw [Nat.choose_symm_add]
  · exact absurd ⟨by omega, by omega⟩ hjk

/-- If `j` and `k` are odd, then `c(j,k) = c(k,j)` and `c(i,j) c(i+j,k) = 0`. -/
theorem cNFs_superid_odd {i j k : ℕ} (hi : 1 ≤ i) (hj : j % 2 = 1) (hk : k % 2 = 1) :
    cNFs j k = cNFs k j ∧ cNFs i j * cNFs (i + j) k = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, j = 2 * b + 1 := ⟨j / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 * c + 1 := ⟨k / 2, by omega⟩
  refine ⟨by rw [cNFs_odd_odd, cNFs_odd_odd, add_comm, Nat.choose_symm_add], ?_⟩
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · rw [cNFs_even_odd _ _ (by omega), zero_mul]
  · rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, cNFs_even_odd _ _ (by omega),
      mul_zero]

theorem zmod2_natCast_eq_one {m : ℕ} : (m : ZMod 2) = 1 ↔ m % 2 = 1 := by
  rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by simp, ZMod.natCast_eq_natCast_iff']

theorem zmod2_natCast_eq_zero {m : ℕ} : (m : ZMod 2) = 0 ↔ m % 2 = 0 := by
  rw [show (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) by simp, ZMod.natCast_eq_natCast_iff']

/-- `{i < n | i even}` has `⌈n/2⌉` elements. -/
def evenEquiv (n : ℕ) : {i : Fin n // (i : ℕ) % 2 = 0} ≃ Fin ((n + 1) / 2) where
  toFun i := ⟨(i.1 : ℕ) / 2, by have := i.1.isLt; omega⟩
  invFun j := ⟨⟨2 * j, by have := j.isLt; omega⟩, by simp⟩
  left_inv i := by
    ext
    simp only
    have := i.2
    omega
  right_inv j := by
    ext
    simp

/-- `{i < n | i odd}` has `⌊n/2⌋` elements. -/
def oddEquiv (n : ℕ) : {i : Fin n // (i : ℕ) % 2 = 1} ≃ Fin (n / 2) where
  toFun i := ⟨(i.1 : ℕ) / 2, by have := i.1.isLt; have := i.2; omega⟩
  invFun j := ⟨⟨2 * j + 1, by have := j.isLt; omega⟩, by simp⟩
  left_inv i := by
    ext
    simp only
    have := i.2
    omega
  right_inv j := by
    ext
    simp only
    omega

namespace NFs

variable (K : Type*) [Field K] (n : ℕ)

/-- The automorphisms `t_a = diag(a, a², …, aⁿ)`, `a ≠ 0`; they form the torus `T`. -/
def torus : Subgroup ((NFs K n).Alg ≃ₐ[K] (NFs K n).Alg) where
  carrier := {φ | ∃ a : K, a ≠ 0 ∧ ∀ k, φ ((NFs K n).vec k) = a ^ k • (NFs K n).vec k}
  mul_mem' := by
    rintro φ ψ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    refine ⟨a * b, mul_ne_zero ha hb, fun k => ?_⟩
    rw [AlgEquiv.mul_apply, h', map_smul, h, smul_smul]
    congr 1
    ring
  one_mem' := ⟨1, one_ne_zero, fun k => by simp⟩
  inv_mem' := by
    rintro φ ⟨a, ha, h⟩
    refine ⟨a⁻¹, inv_ne_zero ha, fun k => φ.injective ?_⟩
    rw [show φ (φ⁻¹ ((NFs K n).vec k)) = (NFs K n).vec k from φ.apply_symm_apply _, map_smul, h,
      smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]

variable {K n} in
theorem vec_mem_span_deg (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (NFs K n).vec k ∈ Submodule.span K
      ((NFs K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) = (k : ZMod d)}) := by
  by_cases hkn : k ≤ n
  · rw [(NFs K n).vec_eq_e hk hkn]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change (((k - 1 : ℕ) + 1 : ℕ) : ZMod d) = (k : ZMod d)
    rw [Nat.sub_add_cancel hk]
  · rw [(NFs K n).vec_eq_zero (Or.inr (by omega))]
    exact Submodule.zero_mem _

variable {K n} in
theorem e_mul_e_mem (d : ℕ) (i j : Fin n) :
    (NFs K n).e i * (NFs K n).e j ∈ Submodule.span K ((NFs K n).e ''
      {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) =
        (((i : ℕ) + 1 : ℕ) : ZMod d) + (((j : ℕ) + 1 : ℕ) : ZMod d)}) := by
  rw [← (NFs K n).vec_succ, ← (NFs K n).vec_succ, NFs_mul K n (by omega) (by omega),
    ← Nat.cast_add]
  exact Submodule.smul_mem _ _ (vec_mem_span_deg d (by omega))

variable {K n} in
theorem e_mem_parity (i : Fin n) : (NFs K n).e i ∈ (NFs K n).parity ((NFs K n).par i) := by
  rw [Table.parity_eq_span]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

/-- The grading `Γ^s(d)` of (g:thm:supergrad): `deg e_k = k̄ ∈ ℤ_d`;
for `d = 0` this is `deg e_k = k ∈ ℤ`. -/
noncomputable def grading (d : ℕ) : Grading (NFs K n).parity (ZMod d) :=
  Grading.ofBasis (NFs K n).e (NFs K n).par e_mem_parity (fun i => ((i : ℕ) + 1 : ℕ))
    (e_mul_e_mem d)

/-- The products of basis vectors of `NF^s_5` listed in the example after g:cor:parity:
`e_1 e_j = e_{j+1}` (`j ≤ 4`), `e_2 e_2 = e_4`, `e_3 e_1 = e_4`, `e_3 e_2 = 2 e_5`, and all other
products are zero. -/
def exampleFiveMul (i j : ℕ) : ℕ :=
  if i = 1 ∧ j ≤ 4 then 1
  else if i = 2 ∧ j = 2 then 1
  else if i = 3 ∧ j = 1 then 1
  else if i = 3 ∧ j = 2 then 2
  else 0

variable {K n}

/-! ### The superalgebra `NF^s_n` (g:def:nfs, g:thm:superclass) -/

theorem par_apply (i : Fin n) : (NFs K n).par i = (((i : ℕ) + 1 : ℕ) : ZMod 2) := rfl

theorem vec_ne_zero {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (NFs K n).vec k ≠ 0 := by
  rw [(NFs K n).vec_eq_e hk hkn]
  exact (NFs K n).e.ne_zero _

theorem vec_mem_parity {k : ℕ} (hk : 1 ≤ k) : (NFs K n).vec k ∈ (NFs K n).parity (k : ZMod 2) := by
  by_cases hkn : k ≤ n
  · rw [(NFs K n).vec_eq_e hk hkn]
    have := e_mem_parity (K := K) (n := n) ⟨k - 1, by omega⟩
    rw [par_apply] at this
    simpa only [Nat.sub_add_cancel hk] using this
  · rw [(NFs K n).vec_eq_zero (Or.inr (by omega))]
    exact Submodule.zero_mem _

theorem mem_parity_iff (p : ZMod 2) (x : (NFs K n).Alg) :
    x ∈ (NFs K n).parity p ↔
      ∀ m, 1 ≤ m → m ≤ n → (m : ZMod 2) ≠ p → (NFs K n).coord m x = 0 := by
  change (∀ i, (NFs K n).par i ≠ p → x i = 0) ↔ _
  constructor
  · intro h m hm hmn hp
    simp only [Table.coord_apply, hm, hmn, and_self, ↓reduceDIte]
    apply h
    rw [par_apply]
    simpa only [Nat.sub_add_cancel hm] using hp
  · intro h i hi
    have := h ((i : ℕ) + 1) (by omega) (by omega) (by rwa [par_apply] at hi)
    rwa [Table.coord_succ] at this

theorem coord_eq_zero_of_mem_parity {p : ZMod 2} {x : (NFs K n).Alg}
    (hx : x ∈ (NFs K n).parity p) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hp : (m : ZMod 2) ≠ p) :
    (NFs K n).coord m x = 0 :=
  (mem_parity_iff p x).1 hx m hm hmn hp

/-- The odd elements are `u = ∑_{i odd} a_i e_i`. -/
theorem mem_parity_one_iff (u : (NFs K n).Alg) :
    u ∈ (NFs K n).parity 1 ↔ ∀ k, 1 ≤ k → k ≤ n → k % 2 = 0 → (NFs K n).coord k u = 0 := by
  rw [mem_parity_iff]
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [Ne, zmod2_natCast_eq_one]
  constructor <;> intro h h' <;> exact h (by omega)

/-- The even elements are `u = ∑_{i even} a_i e_i`. -/
theorem mem_parity_zero_iff (u : (NFs K n).Alg) :
    u ∈ (NFs K n).parity 0 ↔ ∀ k, 1 ≤ k → k ≤ n → k % 2 = 1 → (NFs K n).coord k u = 0 := by
  rw [mem_parity_iff]
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [Ne, zmod2_natCast_eq_zero]
  constructor <;> intro h h' <;> exact h (by omega)

theorem gamma_ne_zero (i j k : Fin n) (h : (NFs K n).γ i j k ≠ 0) :
    (k : ℕ) + 1 = ((i : ℕ) + 1) + ((j : ℕ) + 1) := by
  simp only [NFs, Table.ofNat, chainCoeff] at h
  split_ifs at h with h'
  · exact h'.1.symm
  · exact absurd rfl h

theorem isSuperalgebra : IsSuperalgebra (NFs K n).parity := by
  refine Table.isSuperalgebra_parity _ fun i j k h => ?_
  rw [par_apply, par_apply, par_apply, gamma_ne_zero i j k h, Nat.cast_add]

/-- Definition (g:def:nfs): `dim (NF^s_n)_1 = ⌈n/2⌉`. -/
theorem finrank_parity_one : finrank K ((NFs K n).parity 1) = (n + 1) / 2 := by
  have hli : LinearIndependent K
      (fun i : ({i | (NFs K n).par i = 1} : Set (Fin n)) => (NFs K n).e i) :=
    (NFs K n).e.linearIndependent.comp _ Subtype.val_injective
  rw [Table.parity_eq_span, Set.image_eq_range, finrank_span_eq_card hli,
    Fintype.card_eq_nat_card]
  have e : ({i | (NFs K n).par i = 1} : Set (Fin n)) ≃ {i : Fin n // (i : ℕ) % 2 = 0} :=
    Equiv.subtypeEquivRight fun i => by
      rw [Set.mem_ofPred_eq, par_apply, zmod2_natCast_eq_one]
      omega
  rw [Nat.card_congr (e.trans (evenEquiv n)), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Definition (g:def:nfs): `dim (NF^s_n)_0 = ⌊n/2⌋`. -/
theorem finrank_parity_zero : finrank K ((NFs K n).parity 0) = n / 2 := by
  have hli : LinearIndependent K
      (fun i : ({i | (NFs K n).par i = 0} : Set (Fin n)) => (NFs K n).e i) :=
    (NFs K n).e.linearIndependent.comp _ Subtype.val_injective
  rw [Table.parity_eq_span, Set.image_eq_range, finrank_span_eq_card hli,
    Fintype.card_eq_nat_card]
  have e : ({i | (NFs K n).par i = 0} : Set (Fin n)) ≃ {i : Fin n // (i : ℕ) % 2 = 1} :=
    Equiv.subtypeEquivRight fun i => by
      rw [Set.mem_ofPred_eq, par_apply, zmod2_natCast_eq_zero]
      omega
  rw [Nat.card_congr (e.trans (oddEquiv n)), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Zinbiel superidentity for the basis vectors `e_i, e_j, e_k`. -/
theorem superid_vec {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (NFs K n).vec i * (NFs K n).vec j * (NFs K n).vec k =
      (NFs K n).vec i * ((NFs K n).vec j * (NFs K n).vec k) +
        koszulSign (j : ZMod 2) (k : ZMod 2) •
          ((NFs K n).vec i * ((NFs K n).vec k * (NFs K n).vec j)) := by
  have hmul : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
      (NFs K n).vec i * (NFs K n).vec j = (cNFs i j : K) • (NFs K n).vec (i + j) := NFs_mul K n
  rw [hmul hi hj, hmul hj hk, hmul hk hj, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    hmul (by omega) hk, hmul hi (by omega), hmul hi (by omega), add_comm k j, add_assoc,
    smul_smul, smul_smul, smul_smul]
  by_cases hjk : j % 2 = 1 ∧ k % 2 = 1
  · obtain ⟨h1, h2⟩ := cNFs_superid_odd hi hjk.1 hjk.2
    have hs : koszulSign (j : ZMod 2) (k : ZMod 2) = -1 := by
      simp [koszulSign, zmod2_natCast_eq_one, hjk]
    rw [hs, h1, ← Nat.cast_mul, h2]
    simp
  · have hs : koszulSign (j : ZMod 2) (k : ZMod 2) = 1 := by
      simp only [koszulSign, zmod2_natCast_eq_one]
      exact ite_eq_right hjk
    rw [hs, one_smul, ← add_smul]
    congr 1
    rw [← add_mul]
    have := congrArg (Nat.cast : ℕ → K) (cNFs_superid hi hj hk hjk)
    push_cast at this
    exact this

/-- Theorem (g:thm:superclass): `NF^s_n` is a Zinbiel superalgebra. -/
theorem isZinbielSuperalgebra : IsZinbielSuperalgebra (NFs K n).parity := by
  refine isZinbielSuperalgebra_of_basis isSuperalgebra (NFs K n).e (NFs K n).par e_mem_parity
    fun i j k => ?_
  rw [← (NFs K n).vec_succ, ← (NFs K n).vec_succ, ← (NFs K n).vec_succ, par_apply, par_apply]
  exact superid_vec (by omega) (by omega) (by omega)

theorem vec_one_mul {k : ℕ} (hk : 1 ≤ k) :
    (NFs K n).vec 1 * (NFs K n).vec k = (NFs K n).vec (k + 1) := by
  rw [NFs_mul K n le_rfl hk, cNFs_one, Nat.cast_one, one_smul, add_comm]

/-- `e_k = ℓ_k(e_1)`. -/
theorem vec_eq_lpow {k : ℕ} (hk : 1 ≤ k) : (NFs K n).vec k = lpow ((NFs K n).vec 1) k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [lpow_succ _ hk, ← ih, vec_one_mul hk]

/-- Theorem (g:thm:superclass): `(NF^s_n)^k = ⟨e_k, …, e_n⟩` for `k ≥ 1`. -/
theorem leftPow_eq {k : ℕ} (hk : 1 ≤ k) :
    leftPow K (NFs K n).Alg k = Submodule.span K ((NFs K n).vec '' Set.Icc k n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ m, (NFs K 0).vec m = 0 := fun m => (NFs K 0).vec_eq_zero (by omega)
    have hbot : ∀ S : Submodule K (NFs K 0).Alg, S = ⊥ := fun S =>
      (Submodule.eq_bot_iff S).2 fun x _ => funext fun i => i.elim0
    rw [hbot (leftPow K _ k), hbot (Submodule.span K _)]
  induction k, hk using Nat.le_induction with
  | base => exact ((NFs K n).span_vec_eq_top).symm
  | succ k hk ih =>
    rw [leftPow_succ hk, ih]
    refine Table.map₂_top_span_vec _ hn (fun i j hi _ hj => ?_) fun m hm hmn => ?_
    · rw [NFs_mul K n hi (by have := hj.1; omega)]
      refine Submodule.smul_mem _ _ ?_
      by_cases h : i + j ≤ n
      · exact Submodule.subset_span ⟨i + j, ⟨by have := hj.1; omega, h⟩, rfl⟩
      · rw [Table.vec_eq_zero _ (Or.inr (by omega))]; exact Submodule.zero_mem _
    · refine ⟨m - 1, ⟨by omega, by omega⟩, ?_⟩
      rw [vec_one_mul (by omega), Nat.sub_add_cancel (by omega)]

/-- Theorem (g:thm:superclass): `NF^s_n` is null-filiform. -/
theorem isNullFiliform : IsNullFiliform K (NFs K n).Alg n := by
  refine ⟨Module.Finite.of_basis (NFs K n).e, ?_, fun k hk _ => ?_⟩
  · rw [finrank_eq_card_basis (NFs K n).e, Fintype.card_fin]
  · rw [leftPow_eq hk, Table.finrank_span_vec _ hk le_rfl]

/-- Theorem (g:thm:superclass): the odd part of `NF^s_n` is nonzero. -/
theorem parity_one_ne_bot (hn : 1 ≤ n) : (NFs K n).parity 1 ≠ ⊥ := by
  intro h
  have := vec_mem_parity (K := K) (n := n) (k := 1) le_rfl
  rw [Nat.cast_one, h, Submodule.mem_bot] at this
  exact vec_ne_zero le_rfl hn this

/-- Theorem (g:thm:superclass): every `n`-dimensional null-filiform Zinbiel superalgebra with a
nonzero odd part is isomorphic to `NF^s_n`. -/
theorem unique {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    (hA : IsNullFiliform K A n) (hodd : P 1 ≠ ⊥) : SuperIsomorphic (NFs K n).parity P := by
  have := hA.finite
  have hS := hP.isSuperalgebra
  have hfin := hA.finrank_leftPow
  have hn : 1 ≤ n := by
    by_contra h0
    have h1 : finrank K A = 0 := by rw [hA.finrank_eq]; omega
    have : Subsingleton A := finrank_zero_iff.1 h1
    exact hodd (Submodule.eq_bot_of_subsingleton)
  -- a homogeneous element outside `Z²`
  have h2ne : leftPow K A 2 ≠ ⊤ := by
    intro h
    have := hfin 2 (by omega) (by omega)
    rw [h, finrank_top, hA.finrank_eq] at this
    omega
  obtain ⟨i, u, huP, hu2⟩ : ∃ i u, u ∈ P i ∧ u ∉ leftPow K A 2 := by
    by_contra hcon
    push Not at hcon
    apply h2ne
    rw [eq_top_iff, ← hS.iSup_eq_top, iSup_le_iff]
    exact fun i x hx => hcon i x hx
  -- `Z = K u ⊕ Z²`
  have htop : Submodule.span K {u} ⊔ leftPow K A 2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hlt : leftPow K A 2 < Submodule.span K {u} ⊔ leftPow K A 2 :=
      lt_of_le_of_ne le_sup_right fun h => hu2 (by
        rw [h]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self u))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := hfin 2 (by omega) (by omega)
    have h3 := Submodule.finrank_le (Submodule.span K {u} ⊔ leftPow K A 2)
    rw [hA.finrank_eq] at h3 ⊢
    omega
  -- `Z^k = K ℓ_k(u) + Z^{k+1}`
  have hkey : ∀ k, 1 ≤ k →
      leftPow K A k ≤ Submodule.span K {lpow u k} ⊔ leftPow K A (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      change ⊤ ≤ Submodule.span K {u} ⊔ leftPow K A 2
      rw [htop]
    | succ k hk ih =>
      rw [leftPow_succ hk, Submodule.map₂_le]
      intro x _ y hy
      have hx : x ∈ Submodule.span K {u} ⊔ leftPow K A 2 := by rw [htop]; exact Submodule.mem_top
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 (ih hy)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy1
      change (a • u + x2) * (b • lpow u k + y2) ∈ _
      have e : (a • u + x2) * (b • lpow u k + y2) = (a * b) • lpow u (k + 1) +
          (a • (u * y2) + (b • (x2 * lpow u k) + x2 * y2)) := by
        rw [lpow_succ u hk]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        module
      rw [e]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨a * b, rfl⟩) ?_
      refine add_mem (Submodule.smul_mem _ _ ?_) (add_mem (Submodule.smul_mem _ _ ?_) ?_)
      · have := mul_mem_leftPow hP (i := 1) (j := k + 1) le_rfl (by omega)
          (Submodule.mem_top : u ∈ (⊤ : Submodule K A)) hy2
        rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at this
      · have := mul_mem_leftPow hP (i := 2) (j := k) (by omega) hk hx2 (lpow_mem_leftPow u hk)
        rwa [show 2 + k = k + 1 + 1 by omega] at this
      · exact leftPow_anti (by omega) (by omega)
          (mul_mem_leftPow hP (i := 2) (j := k + 1) (by omega) (by omega) hx2 hy2)
  have hZbot : leftPow K A (n + 1) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have := hfin (n + 1) (by omega) le_rfl
    omega
  have hl0 : ∀ k, n < k → lpow u k = 0 := fun k hk => by
    have := leftPow_anti (A := A) (K := K) (by omega : 1 ≤ n + 1) hk (lpow_mem_leftPow u (by omega))
    rwa [hZbot, Submodule.mem_bot] at this
  -- `ℓ_1(u), …, ℓ_n(u)` span `Z`
  let b : Fin n → A := fun i => lpow u ((i : ℕ) + 1)
  have hspan : ∀ k, 1 ≤ k → k ≤ n + 1 →
      leftPow K A k ≤ Submodule.span K (Set.range b) := by
    intro k
    induction hd : n + 1 - k using Nat.strong_induction_on generalizing k with
    | _ d ih =>
    intro hk hkn
    rcases hkn.lt_or_eq with hlt | rfl
    · refine (hkey k hk).trans (sup_le ?_ (ih (n + 1 - (k + 1)) (by omega) (k + 1) rfl
        (by omega) (by omega)))
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp only [b]; congr 1; omega⟩
    · rw [hZbot]
      exact bot_le
  have htop' : ⊤ ≤ Submodule.span K (Set.range b) := hspan 1 le_rfl (by omega)
  have hcard : Fintype.card (Fin n) = finrank K A := by rw [Fintype.card_fin, hA.finrank_eq]
  let e' := basisOfTopLeSpanOfCardEqFinrank b htop' hcard
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  -- `u` is odd
  have hu1 : u ∈ P 1 := by
    have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases h01 i with rfl | rfl
    · exfalso
      have hall : ⊤ ≤ P 0 := htop'.trans (Submodule.span_le.2 (by
        rintro _ ⟨j, rfl⟩
        have := lpow_mem hS huP (k := (j : ℕ) + 1) (by omega)
        rwa [smul_zero] at this))
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hodd
      exact absurd (hS.degree_unique hv0 hv (hall Submodule.mem_top)) (by decide)
    · exact huP
  -- the isomorphism
  have hrepr : ∀ m, 1 ≤ m → e'.repr (lpow u m) = (NFs K n).e.repr ((NFs K n).vec m) := by
    intro m hm
    by_cases hmn : m ≤ n
    · rw [(NFs K n).vec_eq_e hm hmn, show lpow u m = e' ⟨m - 1, by omega⟩ by
        rw [he']; simp only [b]; congr 1; omega, Basis.repr_self, Basis.repr_self]
    · rw [hl0 m (by omega), (NFs K n).vec_eq_zero (Or.inr (by omega)), map_zero, map_zero]
  have hmul : ∀ i j k, e'.repr (e' i * e' j) k =
      (NFs K n).e.repr ((NFs K n).e i * (NFs K n).e j) k := by
    intro i j k
    rw [he', he', ← (NFs K n).vec_succ, ← (NFs K n).vec_succ]
    simp only [b]
    rw [lpow_mul_lpow_of_odd hP hu1 (by omega) (by omega), NFs_mul K n (by omega) (by omega),
      map_smul, map_smul, hrepr _ (by omega)]
  have hpar : ∀ i, e' i ∈ P ((NFs K n).par i) := fun i => by
    rw [he', par_apply]
    have := lpow_mem hS hu1 (k := (i : ℕ) + 1) (by omega)
    rwa [nsmul_one] at this
  obtain ⟨φ, hφP, -⟩ := exists_superIso_of_same_table isSuperalgebra hS (NFs K n).e e' hmul
    (NFs K n).par e_mem_parity hpar
  exact ⟨φ, hφP⟩

/-! ### Automorphisms (g:prop:superaut, g:lem:superNT) -/

/-- The subspaces `Z_m = ⟨e_k | k ≥ m⟩`; `Z_m = (NF^s_n)^m` for `m ≥ 1`. -/
def Z (m : ℕ) : Submodule K (NFs K n).Alg := Submodule.span K ((NFs K n).vec '' Set.Ici m)

theorem vec_mem_Z {m k : ℕ} (h : m ≤ k) : (NFs K n).vec k ∈ Z (K := K) (n := n) m :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem Z_anti {m m' : ℕ} (h : m ≤ m') : Z (K := K) (n := n) m' ≤ Z m :=
  Submodule.span_mono (Set.image_mono fun _ hk => le_trans h hk)

theorem mem_Z_iff {m : ℕ} (x : (NFs K n).Alg) :
    x ∈ Z m ↔ ∀ k, 1 ≤ k → k ≤ n → k < m → (NFs K n).coord k x = 0 := by
  rw [Z, Table.mem_span_vec_iff]
  refine ⟨fun h k hk hkn hkm => h k hk hkn (by simpa using hkm),
    fun h k hk hkn hkS => h k hk hkn (by simpa using hkS)⟩

theorem coord_eq_zero_of_mem_Z {m k : ℕ} {x : (NFs K n).Alg} (hx : x ∈ Z m) (hk : k < m) :
    (NFs K n).coord k x = 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · exact (mem_Z_iff x).1 hx k h.1 h.2 hk
  · simp only [Table.coord_apply, h, ↓reduceDIte]

theorem Z_one : Z (K := K) (n := n) 1 = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (NFs K n).span_vec_eq_top]
  exact Submodule.span_mono (Set.image_mono fun _ hk => hk.1)

theorem Z_eq_bot {m : ℕ} (h : n < m) : Z (K := K) (n := n) m = ⊥ := by
  rw [Z, Submodule.span_eq_bot]
  rintro _ ⟨k, hk, rfl⟩
  exact (NFs K n).vec_eq_zero (Or.inr (by simp only [Set.mem_Ici] at hk; omega))

theorem mul_mem_Z {a b : ℕ} {x y : (NFs K n).Alg} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : x ∈ Z a)
    (hy : y ∈ Z b) : x * y ∈ Z (a + b) := by
  have : Submodule.map₂ (LinearMap.mul K _) (Z (K := K) (n := n) a) (Z b) ≤ Z (a + b) := by
    rw [Z, Z, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    simp only [Set.mem_Ici] at hi hj
    simp only [LinearMap.mul_apply', SetLike.mem_coe]
    rw [NFs_mul K n (by omega) (by omega)]
    exact Submodule.smul_mem _ _ (vec_mem_Z (by omega))
  exact this (Submodule.apply_mem_map₂ _ hx hy)

/-- `ℓ_k(u) ∈ a_1^k e_k + Z_{k+1}`. -/
theorem lpow_sub_mem_Z (u : (NFs K n).Alg) {k : ℕ} (hk : 1 ≤ k) :
    lpow u k - (NFs K n).coord 1 u ^ k • (NFs K n).vec k ∈ Z (k + 1) := by
  set a := (NFs K n).coord 1 u
  set V := (NFs K n).vec
  have hw' : u - a • V 1 ∈ Z 2 := (mem_Z_iff _).2 fun m hm hmn hm2 => by
    obtain rfl : m = 1 := by omega
    simp [a, V, Table.coord_vec, hmn]
  induction k, hk using Nat.le_induction with
  | base => simpa [lpow] using hw'
  | succ k hk ih =>
    obtain ⟨w, hw, hF⟩ : ∃ w ∈ Z (k + 1), lpow u k = a ^ k • V k + w :=
      ⟨_, ih, by abel⟩
    obtain ⟨w', hw'', hu⟩ : ∃ w' ∈ Z 2, u = a • V 1 + w' := ⟨_, hw', by abel⟩
    have h1 : V 1 * V k = V (k + 1) := vec_one_mul hk
    have e : lpow u (k + 1) - a ^ (k + 1) • V (k + 1) =
        a • (V 1 * w) + (a ^ k • (w' * V k) + w' * w) := by
      rw [lpow_succ u hk, hF]
      nth_rewrite 1 [hu]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1]
      module
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ?_) (add_mem (Submodule.smul_mem _ _ ?_) ?_)
    · have := mul_mem_Z (a := 1) (b := k + 1) le_rfl (by omega) (vec_mem_Z le_rfl) hw
      rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at this
    · have := mul_mem_Z (a := 2) (b := k) (by omega) hk hw'' (vec_mem_Z le_rfl)
      rwa [show 2 + k = k + 1 + 1 by omega] at this
    · exact Z_anti (by omega) (mul_mem_Z (a := 2) (b := k + 1) (by omega) (by omega) hw'' hw)

theorem lpow_eq_zero (u : (NFs K n).Alg) {k : ℕ} (hk : n < k) : lpow u k = 0 := by
  have h := lpow_sub_mem_Z u (by omega : 1 ≤ k)
  rw [Z_eq_bot (by omega), Submodule.mem_bot, (NFs K n).vec_eq_zero (Or.inr hk), smul_zero,
    sub_zero] at h
  exact h

theorem coord_lpow (u : (NFs K n).Alg) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ m < k, (NFs K n).coord m (lpow u k) = 0) ∧
      (NFs K n).coord k (lpow u k) = (NFs K n).coord 1 u ^ k := by
  have h := lpow_sub_mem_Z u hk
  have hc : ∀ m, (NFs K n).coord m (lpow u k) = (NFs K n).coord 1 u ^ k *
      (NFs K n).coord m ((NFs K n).vec k) +
        (NFs K n).coord m (lpow u k - (NFs K n).coord 1 u ^ k • (NFs K n).vec k) := fun m => by
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hc, coord_eq_zero_of_mem_Z h (by omega), Table.coord_vec, ite_eq_right (by omega)]
    ring
  · rw [hc, coord_eq_zero_of_mem_Z h (by omega), Table.coord_vec,
      ite_eq_left ⟨hk, hkn, rfl⟩]
    ring

/-- Proposition (g:prop:superaut): for odd `u`, `ℓ_k(u) ∈ a_1^k e_k + ⟨e_{k+2}, e_{k+4}, …⟩`. -/
theorem lpow_sub_mem {u : (NFs K n).Alg} (hu : u ∈ (NFs K n).parity 1) {k : ℕ} (hk : 1 ≤ k) :
    lpow u k - (NFs K n).coord 1 u ^ k • (NFs K n).vec k ∈
      Submodule.span K ((NFs K n).vec '' {m | k + 2 ≤ m ∧ m % 2 = k % 2}) := by
  have hZ := lpow_sub_mem_Z u hk
  have hP : lpow u k - (NFs K n).coord 1 u ^ k • (NFs K n).vec k ∈
      (NFs K n).parity (k : ZMod 2) := by
    refine sub_mem ?_ (Submodule.smul_mem _ _ (vec_mem_parity hk))
    have := lpow_mem isSuperalgebra hu hk
    rwa [nsmul_one] at this
  rw [Table.mem_span_vec_iff]
  intro m hm hmn hmS
  by_cases hmk : m < k + 1
  · exact coord_eq_zero_of_mem_Z hZ hmk
  · apply coord_eq_zero_of_mem_parity hP hm hmn
    have : m % 2 ≠ k % 2 := by
      simp only [Set.mem_ofPred_eq, not_and] at hmS
      intro h
      exact hmS (by omega) h
    rwa [Ne, ZMod.natCast_eq_natCast_iff']

theorem exists_aut_lpow {u : (NFs K n).Alg} (hu : u ∈ (NFs K n).parity 1)
    (ha : (NFs K n).coord 1 u ≠ 0) :
    ∃ φ ∈ superAut (NFs K n).parity, ∀ k, 1 ≤ k → k ≤ n → φ ((NFs K n).vec k) = lpow u k := by
  set a := (NFs K n).coord 1 u
  let b : Fin n → (NFs K n).Alg := fun i => lpow u ((i : ℕ) + 1)
  set S := Submodule.span K (Set.range b)
  have hb : ∀ k, 1 ≤ k → k ≤ n → lpow u k ∈ S := fun k hk hkn =>
    Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp only [b]; congr 1; omega⟩
  have hV : ∀ k, 1 ≤ k → k ≤ n → (NFs K n).vec k ∈ S := by
    intro k
    induction hd : n - k using Nat.strong_induction_on generalizing k with
    | _ d ih =>
    intro hk hkn
    have hZ : Z (k + 1) ≤ S := by
      rw [Z, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [Set.mem_Ici] at hj
      by_cases hjn : j ≤ n
      · exact ih (n - j) (by omega) j rfl (by omega) hjn
      · rw [show (NFs K n).vec j = 0 from (NFs K n).vec_eq_zero (Or.inr (by omega))]
        exact Submodule.zero_mem _
    set w := lpow u k - a ^ k • (NFs K n).vec k with hw
    have h : w ∈ Z (k + 1) := lpow_sub_mem_Z u hk
    have hak : a ^ k ≠ 0 := pow_ne_zero _ ha
    have e : (NFs K n).vec k = (a ^ k)⁻¹ • (lpow u k - w) := by
      rw [hw, sub_sub_cancel, inv_smul_smul₀ hak]
    rw [e]
    exact Submodule.smul_mem _ _ (sub_mem (hb k hk hkn) (hZ h))
  have hspan : ⊤ ≤ S := by
    rw [← (NFs K n).span_vec_eq_top, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hV k hk.1 hk.2
  have hcard : Fintype.card (Fin n) = finrank K (NFs K n).Alg := by
    rw [finrank_eq_card_basis (NFs K n).e]
  let e' := basisOfTopLeSpanOfCardEqFinrank b hspan hcard
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  have hrepr : ∀ k, 1 ≤ k → e'.repr (lpow u k) = (NFs K n).e.repr ((NFs K n).vec k) := by
    intro k hk
    by_cases hkn : k ≤ n
    · rw [(NFs K n).vec_eq_e hk hkn, show lpow u k = e' ⟨k - 1, by omega⟩ by
        rw [he']; simp only [b]; congr 1; omega, Basis.repr_self, Basis.repr_self]
    · rw [lpow_eq_zero u (by omega), (NFs K n).vec_eq_zero (Or.inr (by omega)), map_zero,
        map_zero]
  have hmul : ∀ i j k, e'.repr (e' i * e' j) k =
      (NFs K n).e.repr ((NFs K n).e i * (NFs K n).e j) k := by
    intro i j k
    rw [he', he', ← (NFs K n).vec_succ, ← (NFs K n).vec_succ]
    simp only [b]
    rw [lpow_mul_lpow_of_odd isZinbielSuperalgebra hu (by omega) (by omega),
      NFs_mul K n (by omega) (by omega), map_smul, map_smul, hrepr _ (by omega)]
  have hpar : ∀ i, e' i ∈ (NFs K n).parity ((NFs K n).par i) := fun i => by
    rw [he', par_apply]
    have := lpow_mem isSuperalgebra hu (k := (i : ℕ) + 1) (by omega)
    rwa [nsmul_one] at this
  obtain ⟨φ, hφ, hφe⟩ := exists_aut_of_same_table isSuperalgebra (NFs K n).e e' hmul
    (NFs K n).par e_mem_parity hpar
  refine ⟨φ, hφ, fun k hk hkn => ?_⟩
  rw [(NFs K n).vec_eq_e hk hkn, hφe, he']
  simp only [b]
  congr 1
  omega

/-- The automorphism `φ_u : e_k ↦ ℓ_k(u)` of (g:prop:superaut), for an odd `u` with
`c_1(u) ≠ 0`. -/
noncomputable def phi {u : (NFs K n).Alg} (hu : u ∈ (NFs K n).parity 1)
    (ha : (NFs K n).coord 1 u ≠ 0) : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg :=
  Classical.choose (exists_aut_lpow hu ha)

/-- Proposition (g:prop:superaut): `φ_u` is an automorphism of the superalgebra `NF^s_n`. -/
theorem phi_mem {u : (NFs K n).Alg} (hu : u ∈ (NFs K n).parity 1)
    (ha : (NFs K n).coord 1 u ≠ 0) : phi hu ha ∈ superAut (NFs K n).parity :=
  (Classical.choose_spec (exists_aut_lpow hu ha)).1

/-- Proposition (g:prop:superaut): `φ_u(e_k) = ℓ_k(u)` for `1 ≤ k ≤ n`. -/
theorem phi_vec {u : (NFs K n).Alg} (hu : u ∈ (NFs K n).parity 1)
    (ha : (NFs K n).coord 1 u ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    phi hu ha ((NFs K n).vec k) = lpow u k :=
  (Classical.choose_spec (exists_aut_lpow hu ha)).2 k hk hkn

/-- `φ(e_k) = ℓ_k(φ(e_1))` for every automorphism `φ`. -/
theorem aut_apply_vec (φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg) {k : ℕ} (hk : 1 ≤ k) :
    φ ((NFs K n).vec k) = lpow (φ ((NFs K n).vec 1)) k := by
  rw [vec_eq_lpow hk, map_lpow]

/-- Proposition (g:prop:superaut), converse: for an automorphism `φ`, `u = φ(e_1)` is odd. -/
theorem aut_parity_one {φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg}
    (hφ : φ ∈ superAut (NFs K n).parity) : φ ((NFs K n).vec 1) ∈ (NFs K n).parity 1 := by
  have := vec_mem_parity (K := K) (n := n) (k := 1) le_rfl
  rw [Nat.cast_one] at this
  exact (hφ 1 _).2 this

/-- Proposition (g:prop:superaut), converse: `c_1(φ(e_1)) ≠ 0`. -/
theorem aut_coord_one_ne_zero (hn : 1 ≤ n) (φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg) :
    (NFs K n).coord 1 (φ ((NFs K n).vec 1)) ≠ 0 := by
  intro h0
  set V := (NFs K n).vec
  have h1 : φ (V 1) ∈ Z 2 := (mem_Z_iff _).2 fun k hk hkn hk2 => by
    obtain rfl : k = 1 := by omega
    exact h0
  have hall : ∀ k, 1 ≤ k → φ (V k) ∈ Z 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h1
    | succ k hk _ =>
      rw [show V (k + 1) = V 1 * V k from (vec_one_mul hk).symm, map_mul]
      exact Z_anti (by omega) (mul_mem_Z (b := 1) (by omega) le_rfl h1 (by rw [Z_one]; trivial))
  have hx : φ.symm (V 1) ∈ Submodule.span K (V '' Set.Icc 1 n) := by
    rw [(NFs K n).span_vec_eq_top]; trivial
  have hmap := Submodule.mem_map_of_mem (f := (φ : (NFs K n).Alg →ₗ[K] (NFs K n).Alg)) hx
  rw [Submodule.map_span] at hmap
  have hle : Submodule.span K ((φ : (NFs K n).Alg →ₗ[K] (NFs K n).Alg) '' (V '' Set.Icc 1 n)) ≤
      Z 2 := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact hall k hk.1
  have h2 := hle hmap
  simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] at h2
  have := coord_eq_zero_of_mem_Z h2 (by omega : 1 < 2)
  simp [V, Table.coord_vec, hn] at this

theorem aut_ext {φ ψ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg}
    (h : φ ((NFs K n).vec 1) = ψ ((NFs K n).vec 1)) : φ = ψ := by
  refine AlgEquiv.toLinearMap_injective ((NFs K n).e.ext fun i => ?_)
  rw [← (NFs K n).vec_succ]
  simp only [AlgEquiv.toLinearMap_apply]
  rw [aut_apply_vec φ (by omega), aut_apply_vec ψ (by omega), h]

/-- Proposition (g:prop:superaut), converse: every automorphism `φ` is `φ_u` with `u = φ(e_1)`. -/
theorem eq_phi (hn : 1 ≤ n) {φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg}
    (hφ : φ ∈ superAut (NFs K n).parity) :
    φ = phi (aut_parity_one hφ) (aut_coord_one_ne_zero hn φ) := by
  refine aut_ext ?_
  rw [phi_vec _ _ le_rfl hn]
  rfl

/-- Proposition (g:prop:superaut): automorphisms are lower triangular with diagonal
`(a, a², …, aⁿ)`, `a = c_1(φ(e_1)) ≠ 0`. -/
theorem aut_triangular (φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ m < k, (NFs K n).coord m (φ ((NFs K n).vec k)) = 0) ∧
      (NFs K n).coord k (φ ((NFs K n).vec k)) = (NFs K n).coord 1 (φ ((NFs K n).vec 1)) ^ k := by
  rw [aut_apply_vec φ hk]
  exact coord_lpow _ hk hkn

/-- Proposition (g:prop:superaut): `φ ↦ φ(e_1)` is a bijection from `Aut(NF^s_n)` onto the odd
`u = ∑_{i odd} a_i e_i` with `a_1 ≠ 0`; so `Aut(NF^s_n)` is parametrized by
`(a_1, a_3, …) ∈ K^* × K^{⌈n/2⌉ - 1}` (see `mem_parity_one_iff`, `finrank_parity_one`). -/
theorem bijOn_aut (hn : 1 ≤ n) :
    Set.BijOn (fun φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg => φ ((NFs K n).vec 1))
      (superAut (NFs K n).parity)
      {u | u ∈ (NFs K n).parity 1 ∧ (NFs K n).coord 1 u ≠ 0} := by
  refine ⟨fun φ hφ => ⟨aut_parity_one hφ, aut_coord_one_ne_zero hn φ⟩,
    fun φ _ ψ _ h => aut_ext h, fun u hu => ⟨phi hu.1 hu.2, phi_mem hu.1 hu.2, ?_⟩⟩
  change phi hu.1 hu.2 ((NFs K n).vec 1) = u
  rw [phi_vec _ _ le_rfl hn]
  rfl

/-- The automorphism `t_a = diag(a, a², …, aⁿ)`. -/
noncomputable def t (a : Kˣ) : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg :=
  (NFs K n).diagAut (fun i => (i : ℕ) + 1) a gamma_ne_zero

theorem t_vec (a : Kˣ) (k : ℕ) : t a ((NFs K n).vec k) = (a : K) ^ k • (NFs K n).vec k := by
  funext i
  rw [t, Table.diagAut_apply, Table.smul_apply]
  simp only [Table.vec]
  split_ifs with h
  · rw [h]
  · simp

theorem t_mem (a : Kˣ) : t a ∈ torus K n := ⟨a, a.ne_zero, t_vec a⟩

theorem t_mem_superAut (a : Kˣ) : t a ∈ superAut (NFs K n).parity := by
  intro p x
  change (∀ j, (NFs K n).par j ≠ p → (t a x) j = 0) ↔ (∀ j, (NFs K n).par j ≠ p → x j = 0)
  have h : ∀ j, (t a x) j = (a : K) ^ ((j : ℕ) + 1) * x j := fun j => by
    rw [t, Table.diagAut_apply]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero _ a.ne_zero)]

theorem eq_t_of_mem {φ : (NFs K n).Alg ≃ₐ[K] (NFs K n).Alg} (hφ : φ ∈ torus K n) :
    ∃ a : Kˣ, φ = t a := by
  obtain ⟨a, ha, h⟩ := hφ
  refine ⟨Units.mk0 a ha, AlgEquiv.toLinearMap_injective ((NFs K n).e.ext fun i => ?_)⟩
  rw [← (NFs K n).vec_succ]
  simp only [AlgEquiv.toLinearMap_apply, h, t_vec, Units.val_mk0]

theorem torus_le_superAut : torus K n ≤ superAut (NFs K n).parity := fun φ hφ => by
  obtain ⟨a, rfl⟩ := eq_t_of_mem hφ
  exact t_mem_superAut a

theorem coord_t (a : Kˣ) (k : ℕ) (x : (NFs K n).Alg) :
    (NFs K n).coord k (t a x) = (a : K) ^ k * (NFs K n).coord k x := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp only [Table.coord_apply, h, and_self, ↓reduceDIte, t, Table.diagAut_apply]
    rw [Nat.sub_add_cancel h.1]
  · simp only [Table.coord_apply, h, ↓reduceDIte, mul_zero]

/-- The diagonal automorphisms `t_a` form a torus (after g:prop:superaut). -/
theorem isTorus : IsTorus (NFs K n).parity (torus K n) := by
  refine ⟨torus_le_superAut, 1, n, (NFs K n).e, fun i _ => (i : ℤ) + 1,
    fun z => ⟨t (z 0), t_mem _, fun i => ?_⟩, fun φ hφ => ?_⟩
  · rw [← (NFs K n).vec_succ, t_vec]
    simp only [Fin.prod_univ_one]
    rw [show (i : ℤ) + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
  · obtain ⟨a, ha, h⟩ := hφ
    refine ⟨fun _ => Units.mk0 a ha, fun i => ?_⟩
    rw [← (NFs K n).vec_succ, h]
    simp only [Fin.prod_univ_one]
    rw [show (i : ℤ) + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_mk0]

/-- Lemma (g:lem:superNT): `N(T) = T` in `Aut(NF^s_n)`. -/
theorem normalizer_torus [CharZero K] :
    Subgroup.normalizer (torus K n : Set ((NFs K n).Alg ≃ₐ[K] (NFs K n).Alg)) ⊓
      superAut (NFs K n).parity = torus K n := by
  refine le_antisymm (fun M hM => ?_) (le_inf Subgroup.le_normalizer torus_le_superAut)
  obtain ⟨hMN, -⟩ := Subgroup.mem_inf.1 hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_ne_zero, fun k => ?_⟩
    rw [(NFs K 0).vec_eq_zero (by omega), map_zero, smul_zero]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨b, hb⟩ := eq_t_of_mem
    ((Subgroup.mem_normalizer_iff.1 hMN (t (Units.mk0 2 h2))).1 (t_mem _))
  set u := M ((NFs K n).vec 1) with hu_def
  have hu : t b u = (2 : K) • u := by
    rw [← hb, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hu_def,
      show M⁻¹ (M ((NFs K n).vec 1)) = (NFs K n).vec 1 from M.symm_apply_apply _, t_vec, map_smul]
    simp
  have hc : ∀ k, (b : K) ^ k * (NFs K n).coord k u = 2 * (NFs K n).coord k u := fun k => by
    rw [← coord_t, hu, map_smul, smul_eq_mul]
  set a := (NFs K n).coord 1 u
  have ha : a ≠ 0 := aut_coord_one_ne_zero hn M
  have hb2 : (b : K) = 2 := by
    have := hc 1
    rw [pow_one] at this
    exact mul_right_cancel₀ ha this
  have hu' : u = a • (NFs K n).vec 1 := by
    refine Table.ext_coord _ fun k hk hkn => ?_
    rw [map_smul, Table.coord_vec, smul_eq_mul]
    rcases hk.eq_or_lt with rfl | hk'
    · simp [a, hkn]
    · rw [ite_eq_right (by omega), mul_zero]
      have := hc k
      rw [hb2] at this
      have h2k : (2 : K) ^ k ≠ 2 := by
        intro h
        have h' : ((2 ^ k : ℕ) : K) = ((2 ^ 1 : ℕ) : K) := by push_cast; rw [h]
        have := Nat.pow_right_injective le_rfl (Nat.cast_injective h')
        omega
      by_contra hne
      exact h2k (mul_right_cancel₀ hne this)
  refine ⟨a, ha, fun k => ?_⟩
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [aut_apply_vec M h.1, ← hu_def, hu', lpow_smul, ← vec_eq_lpow h.1]
  · rw [(NFs K n).vec_eq_zero (by omega), map_zero, smul_zero]

/-- `T` is a maximal torus (after g:lem:superNT). -/
theorem isMaximalTorus [CharZero K] : IsMaximalTorus (NFs K n).parity (torus K n) := by
  refine ⟨isTorus, fun S hS hTS => le_antisymm (fun s hs => ?_) hTS⟩
  rw [← normalizer_torus]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩,
    hS.1 hs⟩
  · rw [hS.commute hs (hTS hh), mul_inv_cancel_right]
    exact hh
  · have e : h = s⁻¹ * (s * h * s⁻¹) * s := by group
    rw [e, hS.commute (inv_mem hs) (hTS hh), inv_mul_cancel_right]
    exact hh

/-! ### Gradings (g:lem:superhom, g:thm:supergrad, g:cor:parity) -/

/-- Lemma (g:lem:superhom): there are `x ∈ G` and an odd `u ∈ A_x` with `c_1(u) ≠ 0`, and for every
such `u`, `φ_u(e_k) = ℓ_k(u) ∈ A_{kx}`. -/
theorem exists_homogeneous (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs K n).parity G) :
    (∃ x : G, ∃ u ∈ Γ.comp x, u ∈ (NFs K n).parity 1 ∧ (NFs K n).coord 1 u ≠ 0) ∧
    ∀ (x : G) (u : (NFs K n).Alg), u ∈ Γ.comp x → ∀ (hu : u ∈ (NFs K n).parity 1)
      (ha : (NFs K n).coord 1 u ≠ 0) (k : ℕ), 1 ≤ k → k ≤ n →
      phi hu ha ((NFs K n).vec k) = lpow u k ∧ lpow u k ∈ Γ.comp (k • x) := by
  refine ⟨?_, fun x u hux hu ha k hk hkn => ⟨phi_vec hu ha hk hkn, lpow_mem Γ.isGrading hux hk⟩⟩
  have hc1 : (NFs K n).coord 1 ((NFs K n).vec 1) ≠ 0 := by
    rw [Table.coord_vec, ite_eq_left ⟨le_rfl, hn, rfl⟩]
    exact one_ne_zero
  have hlam : ∀ x ∈ (NFs K n).parity (1 + 1), (NFs K n).coord 1 x = 0 := fun x hx =>
    coord_eq_zero_of_mem_parity hx le_rfl hn (by decide)
  obtain ⟨g, v, -, hv, hvP, hv0⟩ := Γ.exists_homogeneous_ne_zero isSuperalgebra
    Γ.isGrading.isGradedSubspace_top isSuperalgebra.isGradedSubspace_top ((NFs K n).coord 1) 1
    hlam Submodule.mem_top hc1
  exact ⟨g, v, hv, hvP, hv0⟩

theorem grading_comp (d : ℕ) (g : ZMod d) : (grading K n d).comp g =
    Submodule.span K ((NFs K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) = g}) := rfl

theorem e_mem_grading (d : ℕ) (i : Fin n) :
    (NFs K n).e i ∈ (grading K n d).comp (((i : ℕ) + 1 : ℕ) : ZMod d) := by
  rw [grading_comp]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

theorem vec_mem_grading (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (NFs K n).vec k ∈ (grading K n d).comp (k : ZMod d) := by
  rw [(NFs K n).vec_eq_e hk hkn]
  have := e_mem_grading (K := K) (n := n) d ⟨k - 1, by omega⟩
  simp only [Nat.sub_add_cancel hk] at this
  exact this

theorem support_grading (d : ℕ) :
    (grading K n d).support = Set.range fun l : Fin n => (((l : ℕ) + 1 : ℕ) : ZMod d) := by
  ext g
  exact (grading K n d).mem_support_iff (NFs K n).e _ (e_mem_grading d) g

theorem card_support_grading (d : Fin n) :
    Nat.card (grading K n d).support = if (d : ℕ) = 0 then n else d := by
  rw [support_grading]
  split_ifs with h
  · have hinj : Function.Injective fun l : Fin n => (((l : ℕ) + 1 : ℕ) : ZMod d) := by
      intro l l' hl
      rw [h] at hl
      exact Fin.ext (by simpa using hl)
    rw [← Nat.card_congr (Equiv.ofInjective _ hinj), Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hd : 0 < (d : ℕ) := Nat.pos_of_ne_zero h
    have : NeZero (d : ℕ) := ⟨h⟩
    have huniv : (Set.range fun l : Fin n => (((l : ℕ) + 1 : ℕ) : ZMod d)) = Set.univ := by
      refine Set.eq_univ_of_forall fun r => ?_
      by_cases hr : r.val = 0
      · refine ⟨⟨(d : ℕ) - 1, by omega⟩, ?_⟩
        simp only
        rw [Nat.sub_add_cancel hd, ZMod.natCast_self, ← ZMod.natCast_zmod_val r, hr, Nat.cast_zero]
      · refine ⟨⟨r.val - 1, by have := ZMod.val_lt r; omega⟩, ?_⟩
        simp only
        rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    rw [huniv, Nat.card_univ, Nat.card_zmod]

/-- Theorem (g:thm:supergrad): in `Γ^s(d)`, `deg e_k = k̄`; the homogeneous subspaces are the
residue classes `⟨e_k | 1 ≤ k ≤ n, k ≡ r (mod d)⟩`. -/
theorem grading_comp_natCast (d r : ℕ) : (grading K n d).comp (r : ZMod d) =
    Submodule.span K ((NFs K n).vec '' {k | 1 ≤ k ∧ k ≤ n ∧ k ≡ r [MOD d]}) := by
  rw [grading_comp]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨(l : ℕ) + 1, ⟨by omega, l.isLt,
      (ZMod.natCast_eq_natCast_iff _ _ _).1 hl⟩, (NFs K n).vec_succ l⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, ⟨hk, hkn, hkr⟩, rfl⟩
    rw [(NFs K n).vec_eq_e hk hkn]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change (((k - 1 : ℕ) + 1 : ℕ) : ZMod d) = r
    rw [Nat.sub_add_cancel hk]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hkr

/-- Theorem (g:thm:supergrad), `d = 0`: the homogeneous subspaces of `Γ^s(0)` are the lines
`K e_k`. -/
theorem grading_zero_comp {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (grading K n 0).comp (k : ℤ) = Submodule.span K {(NFs K n).vec k} := by
  change Submodule.span K ((NFs K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ℤ) = (k : ℤ)}) = _
  rw [(NFs K n).vec_eq_e hk hkn, ← Set.image_singleton]
  congr 2
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- Theorem (g:thm:supergrad), (g:eq:classes) with `N = n`: for `1 ≤ i ≤ n - 1` and `1 ≤ r ≤ i`,
`A_{r̄} = ⟨e_r, e_{r+i}, …, e_{r+m_r i}⟩`, `m_r = m` for `r ≤ p`, `m_r = m - 1` for `r > p`, where
`n = m i + p`, `0 ≤ p ≤ i - 1`. -/
theorem grading_comp_of_le {i r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n - 1) (hr : 1 ≤ r) (hri : r ≤ i) :
    (grading K n i).comp (r : ZMod i) = Submodule.span K
      ((fun t => (NFs K n).vec (r + t * i)) ''
        Set.Iic (if r ≤ n % i then n / i else n / i - 1)) := by
  rw [grading_comp]
  have key : ∀ k, (1 ≤ k ∧ k ≤ n ∧ (k : ZMod i) = r) ↔
      ∃ t, t ≤ (if r ≤ n % i then n / i else n / i - 1) ∧ r + t * i = k := by
    intro k
    constructor
    · rintro ⟨hk, hkn, hkr⟩
      have hm : k ≡ r [MOD i] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hkr
      have hrk : r ≤ k := by
        rcases hri.lt_or_eq with hri' | rfl
        · have := Nat.mod_le k i
          unfold Nat.ModEq at hm
          rw [Nat.mod_eq_of_lt hri'] at hm
          omega
        · unfold Nat.ModEq at hm
          rw [Nat.mod_self] at hm
          exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hrk).1 hm.symm
      refine ⟨c, (NF.classes_le_iff (n := n) hi hr hri hin).1 ?_, ?_⟩
      · rw [mul_comm] at hc
        omega
      · rw [mul_comm] at hc
        omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by omega, (NF.classes_le_iff (n := n) hi hr hri hin).2 ht, ?_⟩
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨t, ht, hk⟩ := (key ((l : ℕ) + 1)).1 ⟨by omega, l.isLt, hl⟩
    exact Submodule.subset_span ⟨t, ht, by simp only; rw [hk]; exact (NFs K n).vec_succ l⟩
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (key (r + t * i)).2 ⟨t, ht, rfl⟩
    simp only
    rw [(NFs K n).vec_eq_e h1 h2]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change (((r + t * i - 1 : ℕ) + 1 : ℕ) : ZMod i) = r
    rw [Nat.sub_add_cancel h1]
    exact h3

/-- If `e_1` is homogeneous, the grading is equivalent to one of the `Γ^s(d)` (proof of
g:thm:supergrad, as in g:lem:NFhom). -/
theorem equivalent_of_homogeneous (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs K n).parity G) {x : G} (hx : (NFs K n).vec 1 ∈ Γ.comp x) :
    ∃ d : Fin n, Γ.Equivalent (grading K n d) := by
  have hv : ∀ k, 1 ≤ k → (NFs K n).vec k ∈ Γ.comp (k • x) := fun k hk => by
    rw [vec_eq_lpow hk]
    exact lpow_mem Γ.isGrading hx hk
  set o := addOrderOf x
  let d : ℕ := if 1 ≤ o ∧ o < n then o else 0
  have hd : d < n := by simp only [d]; split_ifs <;> omega
  refine ⟨⟨d, hd⟩, ?_⟩
  have hdiag : ∀ φ ∈ superAut (NFs K n).parity, ∀ i : Fin n,
      (NFs K n).e.repr (φ ((NFs K n).e i)) i ≠ 0 := by
    intro φ _ i
    rw [Table.repr_e, ← (NFs K n).vec_succ, aut_apply_vec φ (by omega),
      (coord_lpow _ (by omega) (by omega)).2]
    exact pow_ne_zero _ (aut_coord_one_ne_zero hn φ)
  have hΓ : ∀ i : Fin n, (NFs K n).e i ∈ Γ.comp (((i : ℕ) + 1) • x) := fun i => by
    rw [← (NFs K n).vec_succ]
    exact hv _ (by omega)
  refine (Grading.equivalent_iff_same_partition (NFs K n).e hdiag Γ (grading K n d)
    (fun i => ⟨_, hΓ i⟩) (fun i => ⟨_, e_mem_grading d i⟩)).2 fun i j => ?_
  rw [Γ.sameComponent_iff (NFs K n).e _ hΓ, (grading K n d).sameComponent_iff (NFs K n).e _
    (e_mem_grading d), nsmul_eq_nsmul_iff_modEq, ZMod.natCast_eq_natCast_iff]
  simp only [d]
  split_ifs with h
  · rfl
  · rw [Nat.modEq_zero_iff]
    rcases Nat.eq_zero_or_pos o with ho | ho
    · rw [show addOrderOf x = 0 from ho, Nat.modEq_zero_iff]
    · have hon : n ≤ addOrderOf x := by change n ≤ o; omega
      constructor
      · intro hm
        have := Nat.ModEq.add_right_cancel' 1 hm
        unfold Nat.ModEq at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      · intro hm
        rw [hm]

/-- Theorem (g:thm:supergrad): every grading of the superalgebra `NF^s_n` by an abelian group is
equivalent to exactly one of the `n` gradings `Γ^s(0), …, Γ^s(n-1)`. -/
theorem gradings_classification (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs K n).parity G) : ∃! d : Fin n, Γ.Equivalent (grading K n d) := by
  obtain ⟨⟨x, u, hux, hu, ha⟩, -⟩ := exists_homogeneous hn Γ
  have hφ := phi_mem hu ha
  have hequiv := Γ.equivalent_pullback (phi hu ha) hφ
  have hx : (NFs K n).vec 1 ∈ (Γ.pullback (phi hu ha) hφ).comp x := by
    change phi hu ha ((NFs K n).vec 1) ∈ Γ.comp x
    rw [phi_vec hu ha le_rfl hn]
    exact hux
  obtain ⟨d, hd⟩ := equivalent_of_homogeneous hn _ hx
  refine ⟨d, hequiv.trans hd, fun d' hd' => ?_⟩
  obtain ⟨-, -, σ, -⟩ := hd'.symm.trans (hequiv.trans hd)
  have h := Nat.card_congr σ
  rw [card_support_grading, card_support_grading] at h
  have := d.isLt
  have := d'.isLt
  exact Fin.ext (by split_ifs at h <;> omega)

/-- Theorem (g:thm:supergrad): `Γ^s(d)` is the eigenspace decomposition of `t_a` with `a` a
primitive `d`-th root of unity (`d ≥ 1`), resp. `a` not a root of unity (`d = 0`; this is
`IsPrimitiveRoot a 0`). -/
theorem grading_isEigenDecomposition (d : ℕ) (a : Kˣ) (ha : IsPrimitiveRoot (a : K) d) :
    (grading K n d).IsEigenDecomposition {t a} := by
  have hζ : ∀ x y : ℕ, (a : K) ^ x = (a : K) ^ y ↔ (x : ZMod d) = y := by
    intro x y
    have hu : IsPrimitiveRoot a d := IsPrimitiveRoot.coe_units_iff.1 ha
    rw [ZMod.natCast_eq_natCast_iff, hu.eq_orderOf, ← pow_eq_pow_iff_modEq,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj]
  intro g hg
  rw [support_grading] at hg
  obtain ⟨l, rfl⟩ := hg
  refine ⟨fun _ => (a : K) ^ ((l : ℕ) + 1), fun v => ?_⟩
  have hr : ∀ m, (NFs K n).e.repr v m = v m := fun m =>
    Pi.basisFun_repr (R := K) (η := Fin n) v m
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [grading_comp, (NFs K n).e.mem_span_image]
  constructor
  · intro hv
    funext m
    rw [t, Table.diagAut_apply, Table.smul_apply]
    by_cases hm : v m = 0
    · rw [hm, mul_zero, mul_zero]
    · have := hv (Finsupp.mem_support_iff.2 (by rw [hr]; exact hm))
      rw [(hζ _ _).2 this]
  · intro hv m hm
    have h := congrFun hv m
    rw [t, Table.diagAut_apply, Table.smul_apply] at h
    have hvm : v m ≠ 0 := by rw [← hr]; exact Finsupp.mem_support_iff.1 hm
    exact (hζ _ _).1 (mul_right_cancel₀ hvm h)

theorem exists_isPrimitiveRoot [CharZero K] [IsAlgClosed K] (d : ℕ) :
    ∃ a : Kˣ, IsPrimitiveRoot (a : K) d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Units.mk0 2 two_ne_zero, ⟨pow_zero _, fun l hl => ?_⟩⟩
    rw [Units.val_mk0] at hl
    have h' : ((2 ^ l : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact hl
    have := Nat.cast_injective h'
    rw [Nat.pow_eq_one] at this
    rcases this with h | h
    · omega
    · rw [h]
  · have : NeZero ((d : ℕ) : K) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
    exact ⟨Units.mk0 z (hz.ne_zero (by omega)), by simpa using hz⟩

/-- Theorem (g:thm:supergrad): all `Γ^s(d)` are cyclic. -/
theorem grading_isCyclic [CharZero K] [IsAlgClosed K] (d : ℕ) : (grading K n d).IsCyclic := by
  obtain ⟨a, ha⟩ := exists_isPrimitiveRoot (K := K) d
  exact ⟨t a, t_mem_superAut a, grading_isEigenDecomposition d a ha⟩

/-- Theorem (g:thm:supergrad): all `Γ^s(d)` are toral. -/
theorem grading_isToral [CharZero K] [IsAlgClosed K] (d : ℕ) : (grading K n d).IsToral := by
  obtain ⟨a, ha⟩ := exists_isPrimitiveRoot (K := K) d
  exact ⟨torus K n, isTorus, {t a}, Set.singleton_subset_iff.2 (t_mem a),
    grading_isEigenDecomposition d a ha⟩

/-- Corollary (g:cor:parity): `Γ^s(d)`, `0 ≤ d ≤ n - 1`, refines the parity iff `d` is even
(including `d = 0`). -/
theorem grading_refinesParity_iff (d : Fin n) :
    (grading K n d).RefinesParity ↔ Even (d : ℕ) := by
  obtain ⟨d, hd⟩ := d
  simp only
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h1 : 1 + d ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
    obtain ⟨p, hp⟩ := h ((1 : ℕ) : ZMod d)
    have hv1 := vec_mem_grading (K := K) (n := n) d (k := 1) le_rfl (by omega)
    have hv2 : (NFs K n).vec (1 + d) ∈ (grading K n d).comp ((1 : ℕ) : ZMod d) := by
      have := vec_mem_grading (K := K) (n := n) d (k := 1 + d) (by omega) h1
      rwa [Nat.cast_add, ZMod.natCast_self, add_zero] at this
    have e1 := isSuperalgebra.degree_unique (vec_ne_zero le_rfl (by omega)) (hp hv1)
      (vec_mem_parity (K := K) (n := n) (k := 1) le_rfl)
    have e2 := isSuperalgebra.degree_unique (vec_ne_zero (by omega) h1) (hp hv2)
      (vec_mem_parity (K := K) (n := n) (k := 1 + d) (by omega))
    rw [e1, eq_comm, ZMod.natCast_eq_natCast_iff'] at e2
    obtain ⟨m, rfl⟩ := hodd
    omega
  · intro hev g
    by_cases hg : ∃ l : Fin n, (((l : ℕ) + 1 : ℕ) : ZMod d) = g
    · obtain ⟨l, rfl⟩ := hg
      refine ⟨(NFs K n).par l, ?_⟩
      rw [grading_comp, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      have hpar : (NFs K n).par m = (NFs K n).par l := by
        rw [par_apply, par_apply]
        have hm' : (((m : ℕ) + 1 : ℕ) : ZMod d) = (((l : ℕ) + 1 : ℕ) : ZMod d) := hm
        rw [ZMod.natCast_eq_natCast_iff] at hm'
        rw [ZMod.natCast_eq_natCast_iff]
        exact Nat.ModEq.of_dvd (even_iff_two_dvd.1 hev) hm'
      rw [← hpar]
      exact e_mem_parity m
    · refine ⟨0, ?_⟩
      rw [grading_comp, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      exact absurd ⟨m, hm⟩ hg

/-- Corollary (g:cor:parity): a grading refines the parity iff it is equivalent to `Γ^s(d)` with
`d` even. -/
theorem refinesParity_iff (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NFs K n).parity G) :
    Γ.RefinesParity ↔ ∃ d : Fin n, Even (d : ℕ) ∧ Γ.Equivalent (grading K n d) := by
  constructor
  · intro h
    obtain ⟨d, hd, -⟩ := gradings_classification hn Γ
    exact ⟨d, (grading_refinesParity_iff d).1 (Grading.RefinesParity.of_equivalent hd.symm h), hd⟩
  · rintro ⟨d, hev, hd⟩
    exact Grading.RefinesParity.of_equivalent hd ((grading_refinesParity_iff d).2 hev)

/-- Corollary (g:cor:parity): up to equivalence, exactly `1 + ⌊(n-1)/2⌋` gradings of `NF^s_n`
refine the parity. -/
theorem card_refinesParity (hn : 1 ≤ n) :
    Nat.card {d : Fin n // (grading K n d).RefinesParity} = 1 + (n - 1) / 2 := by
  have e : {d : Fin n // (grading K n d).RefinesParity} ≃ {i : Fin n // (i : ℕ) % 2 = 0} :=
    Equiv.subtypeEquivRight fun d => by rw [grading_refinesParity_iff, Nat.even_iff]
  rw [Nat.card_congr (e.trans (evenEquiv n)), Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### The example `NF^s_5` -/

/-- Example (after g:cor:parity): the products of basis vectors of `NF^s_5`. -/
theorem example_five_mul {i j : ℕ} (hi : 1 ≤ i) (hi5 : i ≤ 5) (hj : 1 ≤ j) (hj5 : j ≤ 5) :
    (NFs K 5).vec i * (NFs K 5).vec j = (exampleFiveMul i j : K) • (NFs K 5).vec (i + j) := by
  rw [NFs_mul K 5 hi hj]
  by_cases h : i + j ≤ 5
  · have : cNFs i j = exampleFiveMul i j := by
      interval_cases i <;> interval_cases j <;> first | omega | decide
    rw [this]
  · rw [(NFs K 5).vec_eq_zero (Or.inr (by omega)), smul_zero, smul_zero]

/-- Example (after g:cor:parity): `(NF^s_5)_1 = ⟨e_1, e_3, e_5⟩`, `(NF^s_5)_0 = ⟨e_2, e_4⟩`. -/
theorem example_five_parity :
    (NFs K 5).parity 1 = Submodule.span K ((NFs K 5).vec '' {1, 3, 5}) ∧
      (NFs K 5).parity 0 = Submodule.span K ((NFs K 5).vec '' {2, 4}) := by
  refine ⟨?_, ?_⟩ <;> ext x <;> rw [Table.mem_span_vec_iff]
  · rw [mem_parity_one_iff]
    constructor
    · intro h k hk hk5 hS
      exact h k hk hk5 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS; omega)
    · intro h k hk hk5 hk2
      exact h k hk hk5 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
  · rw [mem_parity_zero_iff]
    constructor
    · intro h k hk hk5 hS
      exact h k hk hk5 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS; omega)
    · intro h k hk hk5 hk2
      exact h k hk hk5 (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)

/-- Example (after g:cor:parity): the five gradings `Γ^s(0), …, Γ^s(4)` of `NF^s_5` split the basis
as listed (the same partitions as for `NF_5`). -/
theorem example_five (d : Fin 5) {i j : ℕ} (hi : 1 ≤ i) (hi5 : i ≤ 5) (hj : 1 ≤ j) (hj5 : j ≤ 5) :
    (grading K 5 d).SameComponent ((NFs K 5).vec i) ((NFs K 5).vec j) ↔
      ∃ B ∈ NF.exampleFive d, i ∈ B ∧ j ∈ B := by
  rw [(NFs K 5).vec_eq_e hi hi5, (NFs K 5).vec_eq_e hj hj5,
    (grading K 5 d).sameComponent_iff (NFs K 5).e _ (e_mem_grading d)]
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  rw [ZMod.natCast_eq_natCast_iff]
  fin_cases d <;> interval_cases i <;> interval_cases j <;> decide

/-- Example (after g:cor:parity): exactly `Γ^s(0)`, `Γ^s(2)`, `Γ^s(4)` refine the parity. -/
theorem example_five_refinesParity (d : Fin 5) :
    (grading K 5 d).RefinesParity ↔ (d : ℕ) = 0 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 4 := by
  rw [grading_refinesParity_iff, Nat.even_iff]
  have := d.isLt
  omega

end NFs

end ZinbielGradings
