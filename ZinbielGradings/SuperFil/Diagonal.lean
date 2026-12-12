import ZinbielGradings.SuperFil.Normal

/-!
# Diagonal gradings and diagonal automorphisms (Sections 5.6–5.8)

The diagonal gradings `deg e_k = k x` (`k ≤ N = n - 1`), `deg e_n = y`, the relations (gs:eq:rel)
between `x` and `y`, the partitions `Γ(d; *)`, `Γ(d; k)` of the basis, and the diagonal
automorphisms `t_{a,b} = diag(a, a², …, a^N; b)` of the filiform Zinbiel superalgebras.

The partition `Γ(d; *)` has the code `(d, none)`, and `Γ(d; k)` has the code `(d, some k)`; the
corresponding equivalence relation on the indices `1, …, n` is `BasisPartition.Rel`.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace SFil

open BasisPartition

variable {K : Type*} [Field K] {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-! ### Diagonal gradings of an algebra given by a table -/

section Table

variable {T : Table K n}

/-- All `e_k` are homogeneous, with `deg e_k = k x` for `k ≤ n - 1` and `deg e_n = y`. -/
def HasDegrees (Γ : Grading T.parity G) (x y : G) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → T.vec k ∈ Γ.comp (deg n x y k)

/-- `Γ` is a diagonal grading with `deg e_k = k x` (`k ≤ N`) whose partition of the basis is
`Γ(d; *)` (if `o = none`) or `Γ(d; k)` (if `o = some k`). -/
def Coded (Γ : Grading T.parity G) (d : ℕ) (o : Option ℕ) : Prop :=
  ∃ x y, HasDegrees Γ x y ∧ HasCode n x y d o

theorem vec_ne_zero {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : T.vec k ≠ 0 := by
  rw [T.vec_eq_e hk hkn]
  exact T.e.ne_zero _

theorem HasDegrees.e_mem {Γ : Grading T.parity G} {x y : G} (h : HasDegrees Γ x y) (i : Fin n) :
    T.e i ∈ Γ.comp (deg n x y ((i : ℕ) + 1)) := by
  rw [← T.vec_succ]
  exact h _ (by omega) (by omega)

theorem HasDegrees.isDiagonal {Γ : Grading T.parity G} {x y : G} (h : HasDegrees Γ x y) :
    Γ.IsDiagonal T.e := fun i => ⟨_, h.e_mem i⟩

/-- The homogeneous subspace of degree `g` is spanned by the `e_k` of degree `g`. -/
theorem HasDegrees.comp_eq {Γ : Grading T.parity G} {x y : G} (h : HasDegrees Γ x y) {g : G}
    {S : Set ℕ} (hS : ∀ k, 1 ≤ k → k ≤ n → (deg n x y k = g ↔ k ∈ S)) :
    Γ.comp g = Submodule.span K (T.vec '' S) := by
  rw [Γ.comp_eq_span T.e _ h.e_mem g]
  ext v
  rw [T.e.mem_span_image, Table.mem_span_vec_iff]
  constructor
  · intro hv k hk hkn hkS
    by_contra hne
    have : (⟨k - 1, by omega⟩ : Fin n) ∈ (T.e.repr v).support := by
      rw [Finsupp.mem_support_iff, Table.repr_e]
      simpa only [Nat.sub_add_cancel hk] using hne
    have := hv this
    rw [Set.mem_ofPred_eq] at this
    simp only [Nat.sub_add_cancel hk] at this
    exact hkS ((hS k hk hkn).1 this)
  · intro hv i hi
    have hne := Finsupp.mem_support_iff.1 hi
    rw [Table.repr_e] at hne
    by_contra hcon
    exact hne (hv _ (by omega) (by omega) fun hm =>
      hcon ((hS _ (by omega) (by omega)).2 hm))

/-- If an element of degree `g` has a nonzero `k`-th coordinate, then `deg e_k = g`. -/
theorem HasDegrees.deg_eq {Γ : Grading T.parity G} {x y g : G} (h : HasDegrees Γ x y)
    {v : T.Alg} (hv : v ∈ Γ.comp g) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hvk : T.coord k v ≠ 0) : deg n x y k = g := by
  rw [h.comp_eq (S := {k | deg n x y k = g}) fun k _ _ => Iff.rfl, Table.mem_span_vec_iff] at hv
  by_contra hne
  exact hvk (hv k hk hkn hne)

theorem HasDegrees.sameComponent_iff {Γ : Grading T.parity G} {x y : G} (h : HasDegrees Γ x y)
    {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Γ.SameComponent (T.vec i) (T.vec j) ↔ deg n x y i = deg n x y j := by
  rw [T.vec_eq_e hi hin, T.vec_eq_e hj hjn, Γ.sameComponent_iff T.e _ h.e_mem]
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]

/-- The partition of the basis defined by a grading with the code `(d, o)`. -/
theorem Coded.sameComponent_iff {Γ : Grading T.parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Γ.SameComponent (T.vec i) (T.vec j) ↔ Rel n d o i j := by
  obtain ⟨x, y, h, hc⟩ := h
  rw [h.sameComponent_iff hi hin hj hjn, hc.deg_eq_iff hi hin hj hjn]

/-- Every diagonal grading with `deg e_k = k x` has a code: the partition of the basis is `Γ(d; *)`
or `Γ(d; k)`. -/
theorem HasDegrees.exists_coded {Γ : Grading T.parity G} {x y : G} (h : HasDegrees Γ x y) :
    ∃ d o, Coded Γ d o := by
  obtain ⟨d, o, hc⟩ := exists_code n x y
  exact ⟨d, o, x, y, h, hc⟩

/-- (g:lem:partition) for diagonal gradings: they are equivalent iff the codes of their partitions
coincide. -/
theorem Coded.equivalent_iff_of_diag
    (hdiag : ∀ φ ∈ superAut T.parity, ∀ i, T.e.repr (φ (T.e i)) i ≠ 0)
    {Γ : Grading T.parity G} {Γ' : Grading T.parity H} {d d' : ℕ} {o o' : Option ℕ}
    (hc : Coded Γ d o) (hc' : Coded Γ' d' o') : Γ.Equivalent Γ' ↔ d = d' ∧ o = o' := by
  have h1 : Γ.IsDiagonal T.e := by
    obtain ⟨x, y, hx, -⟩ := hc
    exact hx.isDiagonal
  have h1' : Γ'.IsDiagonal T.e := by
    obtain ⟨x, y, hx, -⟩ := hc'
    exact hx.isDiagonal
  rw [Grading.equivalent_iff_same_partition T.e hdiag Γ Γ' h1 h1']
  have key : ∀ i j : Fin n, (Γ.SameComponent (T.e i) (T.e j) ↔
      Γ'.SameComponent (T.e i) (T.e j)) ↔
      (Rel n d o ((i : ℕ) + 1) ((j : ℕ) + 1) ↔ Rel n d' o' ((i : ℕ) + 1) ((j : ℕ) + 1)) := by
    intro i j
    rw [← T.vec_succ, ← T.vec_succ, hc.sameComponent_iff (by omega) (by omega) (by omega)
      (by omega), hc'.sameComponent_iff (by omega) (by omega) (by omega) (by omega)]
  simp only [key]
  constructor
  · intro hs
    obtain ⟨x, y, -, hx⟩ := hc
    obtain ⟨x', y', -, hx'⟩ := hc'
    refine hx.unique hx' fun i j hi hin hj hjn => ?_
    rw [hx.deg_eq_iff hi hin hj hjn, hx'.deg_eq_iff hi hin hj hjn]
    have := hs ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
    simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using this
  · rintro ⟨rfl, rfl⟩ i j
    exact Iff.rfl

/-! ### The operators `t_{a,b}` -/

/-- `φ = t_{a,b} = diag(a, a², …, a^N; b)`: `e_k ↦ a^k e_k` (`k ≤ N`), `e_n ↦ b e_n`. -/
def IsDiag (φ : T.Alg ≃ₐ[K] T.Alg) (a b : K) : Prop :=
  (∀ k, 1 ≤ k → k < n → φ (T.vec k) = a ^ k • T.vec k) ∧ φ (T.vec n) = b • T.vec n

variable (T) in
/-- The group `D` of diagonal automorphisms of the superalgebra. -/
def D : Subgroup (T.Alg ≃ₐ[K] T.Alg) where
  carrier := {φ | φ ∈ superAut T.parity ∧ ∀ k, 1 ≤ k → k ≤ n → ∃ c : K, φ (T.vec k) = c • T.vec k}
  mul_mem' := by
    intro φ ψ h h'
    refine ⟨mul_mem h.1 h'.1, fun k hk hkn => ?_⟩
    obtain ⟨c, hc⟩ := h.2 k hk hkn
    obtain ⟨c', hc'⟩ := h'.2 k hk hkn
    exact ⟨c' * c, by rw [AlgEquiv.mul_apply, hc', map_smul, hc, smul_smul]⟩
  one_mem' := ⟨one_mem _, fun k _ _ => ⟨1, by simp⟩⟩
  inv_mem' := by
    intro φ h
    refine ⟨inv_mem h.1, fun k hk hkn => ?_⟩
    obtain ⟨c, hc⟩ := h.2 k hk hkn
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, map_eq_zero_iff φ φ.injective] at hc
      exact vec_ne_zero hk hkn hc
    refine ⟨c⁻¹, φ.injective ?_⟩
    rw [show φ (φ⁻¹ (T.vec k)) = T.vec k from φ.apply_symm_apply _, map_smul, hc, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]

theorem IsDiag.mul {φ ψ : T.Alg ≃ₐ[K] T.Alg} {a b a' b' : K} (h : IsDiag φ a b)
    (h' : IsDiag ψ a' b') : IsDiag (φ * ψ) (a * a') (b * b') := by
  refine ⟨fun k hk hkn => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, h'.1 k hk hkn, map_smul, h.1 k hk hkn, smul_smul]
    congr 1
    ring
  · rw [AlgEquiv.mul_apply, h'.2, map_smul, h.2, smul_smul, mul_comm]

theorem IsDiag.inv {φ : T.Alg ≃ₐ[K] T.Alg} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsDiag φ a b) : IsDiag φ⁻¹ a⁻¹ b⁻¹ := by
  refine ⟨fun k hk hkn => φ.injective ?_, φ.injective ?_⟩
  · rw [show φ (φ⁻¹ (T.vec k)) = T.vec k from φ.apply_symm_apply _, map_smul, h.1 k hk hkn,
      smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]
  · rw [show φ (φ⁻¹ (T.vec n)) = T.vec n from φ.apply_symm_apply _, map_smul, h.2,
      smul_smul, inv_mul_cancel₀ hb, one_smul]

variable (T) in
/-- The group of the automorphisms `t_{a,b}` with `(a, b) ∈ R`. -/
def diagSub (R : Subgroup (Kˣ × Kˣ)) : Subgroup (T.Alg ≃ₐ[K] T.Alg) where
  carrier := {φ | φ ∈ superAut T.parity ∧ ∃ p ∈ R, IsDiag φ (p.1 : K) (p.2 : K)}
  mul_mem' := by
    rintro φ ψ ⟨h1, p, hp, h⟩ ⟨h1', q, hq, h'⟩
    exact ⟨mul_mem h1 h1', p * q, mul_mem hp hq, by simpa using h.mul h'⟩
  one_mem' := ⟨one_mem _, 1, one_mem _, fun k _ _ => by simp, by simp⟩
  inv_mem' := by
    rintro φ ⟨h1, p, hp, h⟩
    exact ⟨inv_mem h1, p⁻¹, inv_mem hp, by simpa using h.inv p.1.ne_zero p.2.ne_zero⟩

theorem mem_diagSub_iff {R : Subgroup (Kˣ × Kˣ)} {φ : T.Alg ≃ₐ[K] T.Alg} :
    φ ∈ diagSub T R ↔ φ ∈ superAut T.parity ∧ ∃ p ∈ R, IsDiag φ (p.1 : K) (p.2 : K) := Iff.rfl

theorem IsDiag.apply_vec {φ : T.Alg ≃ₐ[K] T.Alg} {a b : K} (h : IsDiag φ a b) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : φ (T.vec k) = Fil.eig n a b k • T.vec k := by
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [Fil.eig, ite_eq_right hkn.ne]
    exact h.1 k hk hkn
  · rw [Fil.eig, ite_eq_left rfl]
    exact h.2

theorem IsDiag.mem_D {φ : T.Alg ≃ₐ[K] T.Alg} {a b : K} (hφ : φ ∈ superAut T.parity)
    (h : IsDiag φ a b) : φ ∈ D T := ⟨hφ, fun _ hk hkn => ⟨_, h.apply_vec hk hkn⟩⟩

theorem diagSub_le_D (R : Subgroup (Kˣ × Kˣ)) : diagSub T R ≤ D T := by
  rintro φ ⟨h1, p, -, h⟩
  exact h.mem_D h1

theorem IsDiag.coord {φ : T.Alg ≃ₐ[K] T.Alg} {a b : K} (h : IsDiag φ a b) (x : T.Alg)
    (k : ℕ) : T.coord k (φ x) = Fil.eig n a b k * T.coord k x := by
  have : T.coord k ∘ₗ φ.toLinearMap = Fil.eig n a b k • T.coord k := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h.apply_vec hj hjn, map_smul,
      LinearMap.smul_apply, Table.coord_vec]
    by_cases hkj : k = j
    · rw [hkj]
    · rw [ite_eq_right (by omega), smul_zero, smul_zero]
  exact LinearMap.congr_fun this x

theorem IsDiag.unique (hn : 2 ≤ n) {φ : T.Alg ≃ₐ[K] T.Alg} {a b a' b' : K}
    (h : IsDiag φ a b) (h' : IsDiag φ a' b') : a = a' ∧ b = b' := by
  constructor
  · have := smul_left_injective K (vec_ne_zero (T := T) le_rfl (by omega))
      ((h.1 1 le_rfl (by omega)).symm.trans (h'.1 1 le_rfl (by omega)))
    simpa using this
  · exact smul_left_injective K (vec_ne_zero (T := T) (by omega) le_rfl) (h.2.symm.trans h'.2)

/-- The homogeneous subspaces are the eigenspaces of `t_{a,b}` if both partitions of the basis
coincide. -/
theorem Coded.isEigenDecomposition {Γ : Grading T.parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) {φ : T.Alg ≃ₐ[K] T.Alg} {a b : Kˣ} (hφ : IsDiag φ (a : K) (b : K))
    (hab : HasCode n (Additive.ofMul a) (Additive.ofMul b) d o) :
    Γ.IsEigenDecomposition {φ} := by
  obtain ⟨x, y, h, hc⟩ := h
  rw [Γ.isEigenDecomposition_iff T.e _ h.e_mem
    (c := fun _ i => Fil.eig n (a : K) (b : K) ((i : ℕ) + 1)) ?_]
  · simp only [Set.mem_singleton_iff, forall_eq, Fil.eig_eq_iff]
    intro i j
    rw [hc.deg_eq_iff (by omega) (by omega) (by omega) (by omega),
      hab.deg_eq_iff (by omega) (by omega) (by omega) (by omega)]
  · rintro q rfl i
    rw [← T.vec_succ]
    exact hφ.apply_vec (by omega) (by omega)

end Table

/-! ### The relations between the degrees of `e_1` and `e_n` -/

/-- The relations (gs:eq:rel): `y = (N-1) x` if `e_n e_1 ≠ 0`, `y = (N-2) x` if `e_n e_2 ≠ 0`, and
`2 y = s x` if `e_n e_n ∈ K^* e_s`. -/
def RelXY (n : ℕ) (l₁ l₂ ω : K) (s : ℕ) (x y : G) : Prop :=
  (l₁ ≠ 0 → y = (n - 2) • x) ∧ (l₂ ≠ 0 → y = (n - 3) • x) ∧ (ω ≠ 0 → 2 • y = s • x)

section General

variable {c : ℕ → ℕ → ℕ} {p : ℕ → ZMod 2} {q : ZMod 2} {l₁ l₂ ω : K} {s : ℕ}

local notation "T" => extTable K n c p q l₁ l₂ ω s
local notation "E" => extE (n := n) c p q l₁ l₂ ω s

theorem ext_e_mul_e_mem (hn : 5 ≤ n) (hs : s < n) {x y : G} (h : RelXY n l₁ l₂ ω s x y)
    (i j : Fin n) : (T).e i * (T).e j ∈ Submodule.span K ((T).e '' {k : Fin n |
      deg n x y ((k : ℕ) + 1) = deg n x y ((i : ℕ) + 1) + deg n x y ((j : ℕ) + 1)}) := by
  rw [(T).e.mem_span_image]
  intro k hk
  have hk0 : (T).e.repr ((T).e i * (T).e j) k ≠ 0 := Finsupp.mem_support_iff.1 hk
  have he : ((T).vec ((i : ℕ) + 1) * (T).vec ((j : ℕ) + 1)) k =
      if 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n ∧ 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n then
        extCoeff K n c l₁ l₂ ω s ((i : ℕ) + 1) ((j : ℕ) + 1) ((k : ℕ) + 1) else 0 :=
    Table.ofNat_vec_mul_vec_apply _ _ _ _ _
  rw [Table.repr_e, Table.coord_succ, ← (T).vec_succ, ← (T).vec_succ, he,
    ite_eq_left (by omega)] at hk0
  rw [Set.mem_ofPred_eq]
  have hi := i.isLt
  have hj := j.isLt
  have hkn := k.isLt
  unfold extCoeff chainCoeff at hk0
  split_ifs at hk0 with h1 h2 h3 h4 h5
  · rw [deg_of_lt x y h1.1, deg_of_lt x y h1.2, deg_of_lt x y (by omega), ← h2.1, add_nsmul]
  · exact absurd rfl hk0
  · rw [h3.1, deg_last, h3.2.2, h3.2.1, deg_of_lt x y (by omega), deg_of_lt x y (by omega),
      h.1 hk0, ← add_nsmul, show n - 2 + 1 = n - 1 by omega]
  · rw [h4.1, deg_last, h4.2.2, h4.2.1, deg_of_lt x y (by omega), deg_of_lt x y (by omega),
      h.2.1 hk0, ← add_nsmul, show n - 3 + 2 = n - 1 by omega]
  · rw [h5.1, h5.2.1, deg_last, h5.2.2, deg_of_lt x y hs, ← two_nsmul]
    exact (h.2.2 hk0).symm
  · exact absurd rfl hk0

theorem exists_ext_grading (hn : 5 ≤ n) (hs : s < n) {x y : G} (h : RelXY n l₁ l₂ ω s x y) :
    ∃ Γ : Grading (T).parity G, HasDegrees Γ x y := by
  refine ⟨Grading.ofBasis (T).e (T).par (fun i => ?_) (fun i => deg n x y ((i : ℕ) + 1))
    (ext_e_mul_e_mem hn hs h), fun k hk hkn => ?_⟩
  · rw [(T).parity_eq_span]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  · rw [(T).vec_eq_e hk hkn]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change deg n x y (k - 1 + 1) = _
    rw [Nat.sub_add_cancel hk]

namespace Adm

/-- If `e_1` and `e_n` are homogeneous, all `e_k` are, and the degrees satisfy (gs:eq:rel). -/
theorem of_homogeneous (h : Adm K n c p q l₁ l₂ ω s) {Γ : Grading (T).parity G} {x y : G}
    (hx : (T).vec 1 ∈ Γ.comp x) (hy : (T).vec n ∈ Γ.comp y) :
    HasDegrees Γ x y ∧ RelXY n l₁ l₂ ω s x y := by
  have hn := h.hn
  have hk : ∀ k, 1 ≤ k → k < n → (T).vec k ∈ Γ.comp (k • x) := fun k hk hkn => by
    rw [ext_vec_eq_lpow _ _ _ _ _ _ _ h.c_one hk hkn]
    exact lpow_mem Γ.isGrading hx hk
  refine ⟨fun k h1 h2 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h2.lt_or_eq with h2 | rfl
    · rw [deg_of_lt x y h2]
      exact hk k h1 h2
    · rwa [deg_last]
  · have h1 := Γ.isGrading.mul_mem hy hx
    rw [ext_last_mul_one _ _ _ _ _ _ _ (by omega)] at h1
    have h2 := Γ.isGrading.degree_unique (vec_ne_zero (by omega) (by omega))
      ((Submodule.smul_mem_iff _ h0).1 h1) (hk (n - 1) (by omega) (by omega))
    rw [show n - 1 = n - 2 + 1 by omega, add_nsmul, one_nsmul] at h2
    exact add_right_cancel h2
  · have h1 := Γ.isGrading.mul_mem hy (hk 2 (by omega) (by omega))
    rw [ext_last_mul_two _ _ _ _ _ _ _ (by omega)] at h1
    have h2 := Γ.isGrading.degree_unique (vec_ne_zero (by omega) (by omega))
      ((Submodule.smul_mem_iff _ h0).1 h1) (hk (n - 1) (by omega) (by omega))
    rw [show n - 1 = n - 3 + 2 by omega, add_nsmul] at h2
    exact add_right_cancel h2
  · have h1 := Γ.isGrading.mul_mem hy hy
    rw [ext_last_mul_last _ _ _ _ _ _ _ (by omega), ← two_nsmul] at h1
    have hs := h.four_le
    exact Γ.isGrading.degree_unique (vec_ne_zero (by omega) h.lt.le)
      ((Submodule.smul_mem_iff _ h0).1 h1) (hk s (by omega) h.lt)

/-- If `e_1` and `e_n` are eigenvectors of the automorphism `φ`, then `φ = t_{a,b}`, and `a`, `b`
satisfy the multiplicative form of (gs:eq:rel). -/
theorem isDiag_of_apply (h : Adm K n c p q l₁ l₂ ω s) {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : K}
    (h1 : φ ((T).vec 1) = a • (T).vec 1) (h2 : φ ((T).vec n) = b • (T).vec n) :
    ∃ a' b' : Kˣ, (a' : K) = a ∧ (b' : K) = b ∧ IsDiag φ a b ∧
      RelXY n l₁ l₂ ω s (Additive.ofMul a') (Additive.ofMul b') := by
  have hn := h.hn
  have hs := h.four_le
  have hsn := h.lt
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_eq_zero_iff φ φ.injective] at h1
    exact vec_ne_zero le_rfl (by omega) h1
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_eq_zero_iff φ φ.injective] at h2
    exact vec_ne_zero (by omega) le_rfl h2
  have hk : ∀ k, 1 ≤ k → k < n → φ ((T).vec k) = a ^ k • (T).vec k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [h1, pow_one]
    | succ k hk ih =>
      intro hkn
      have e : (T).vec (k + 1) = (T).vec 1 * (T).vec k := by
        rw [ext_mul _ _ _ _ _ _ _ le_rfl hk (by omega), h.c_one k hk, Nat.cast_one, one_smul,
          add_comm 1 k]
      rw [e, map_mul, h1, ih (by omega), smul_mul_smul_comm, pow_succ']
  have hv : ∀ {k : ℕ}, 1 ≤ k → k < n → ∀ {u v : K}, u • (T).vec k = v • (T).vec k → u = v :=
    fun h3 h4 _ _ huv => smul_left_injective K (vec_ne_zero h3 h4.le) huv
  have hu : ∀ {u v : Kˣ}, (u : K) = v → u = v := fun h => Units.ext h
  refine ⟨Units.mk0 a ha, Units.mk0 b hb, rfl, rfl, ⟨hk, h2⟩, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_⟩
  · have e := congrArg φ (ext_last_mul_one c p q l₁ l₂ ω s (n := n) (by omega))
    rw [map_mul, h1, h2, smul_mul_smul_comm, ext_last_mul_one _ _ _ _ _ _ _ (by omega), map_smul,
      hk (n - 1) (by omega) (by omega), smul_smul, smul_smul] at e
    have e := hv (by omega) (by omega) e
    rw [show n - 1 = n - 2 + 1 by omega, pow_succ] at e
    change Units.mk0 b hb = Units.mk0 a ha ^ (n - 2)
    refine hu ?_
    simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
    refine mul_right_cancel₀ (mul_ne_zero ha h0) ?_
    linear_combination e
  · have e := congrArg φ (ext_last_mul_two c p q l₁ l₂ ω s (n := n) (by omega))
    rw [map_mul, hk 2 (by omega) (by omega), h2, smul_mul_smul_comm,
      ext_last_mul_two _ _ _ _ _ _ _ (by omega), map_smul,
      hk (n - 1) (by omega) (by omega), smul_smul, smul_smul] at e
    have e := hv (by omega) (by omega) e
    rw [show n - 1 = n - 3 + 2 by omega, pow_add] at e
    change Units.mk0 b hb = Units.mk0 a ha ^ (n - 3)
    refine hu ?_
    simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) h0) ?_
    linear_combination e
  · have e := congrArg φ (ext_last_mul_last c p q l₁ l₂ ω s (n := n) (by omega))
    rw [map_mul, h2, smul_mul_smul_comm, ext_last_mul_last _ _ _ _ _ _ _ (by omega), map_smul,
      hk s (by omega) hsn, smul_smul, smul_smul] at e
    have e := hv (by omega) hsn e
    change Units.mk0 b hb ^ 2 = Units.mk0 a ha ^ s
    refine hu ?_
    simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
    refine mul_right_cancel₀ h0 ?_
    linear_combination e

/-- `t_{a,b}` is an automorphism of the superalgebra if `a`, `b` satisfy the multiplicative form of
(gs:eq:rel). -/
theorem exists_isDiag (h : Adm K n c p q l₁ l₂ ω s) {a b : Kˣ}
    (hab : RelXY n l₁ l₂ ω s (Additive.ofMul a) (Additive.ofMul b)) :
    ∃ φ ∈ superAut (T).parity, IsDiag φ (a : K) (b : K) := by
  have hn := h.hn
  have hs := h.four_le
  have hsn := h.lt
  have hX := h.ext
  have hE : ∀ {k}, k < n → E k = (T).vec k := fun hk => extE_of_lt _ _ _ _ _ _ _ hk
  have r1 : l₁ ≠ 0 → (b : K) = a ^ (n - 2) := fun h0 => by
    have : b = a ^ (n - 2) := hab.1 h0
    rw [this, Units.val_pow_eq_pow_val]
  have r2 : l₂ ≠ 0 → (b : K) = a ^ (n - 3) := fun h0 => by
    have : b = a ^ (n - 3) := hab.2.1 h0
    rw [this, Units.val_pow_eq_pow_val]
  have r3 : ω ≠ 0 → (b : K) ^ 2 = a ^ s := fun h0 => by
    have : b ^ 2 = a ^ s := hab.2.2 h0
    rw [← Units.val_pow_eq_pow_val, this, Units.val_pow_eq_pow_val]
  obtain ⟨φ, hφP, hφ, hφn⟩ := ext_superIso h.super (by omega) hX.filiform.finrank_eq c p q l₁ l₂ ω s
    (by omega) h.lt h.super (fun k => (a : K) ^ k • E k) ((b : K) • (T).vec n)
    (fun k hk => by rw [hX.zero k hk, smul_zero]) (by
      rw [← Table.span_vec_eq_top, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      rcases hk.2.lt_or_eq with hkn | rfl
      · refine (Submodule.smul_mem_iff _ (pow_ne_zero k a.ne_zero)).1
          (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, ⟨hk.1, by omega⟩, ?_⟩))
        change (a : K) ^ k • E k = _
        rw [hE hkn]
      · exact (Submodule.smul_mem_iff _ b.ne_zero).1 (Submodule.subset_span (Set.mem_insert _ _)))
    (fun i j hi _ hj _ => by
      rw [smul_mul_smul_comm, extE_mul _ _ _ _ _ _ _ hi hj, smul_comm, pow_add])
    (fun i hi _ => by rw [smul_mul_smul_comm, hX.mul_last i hi, smul_zero])
    (by
      rw [smul_mul_smul_comm, hX.last_one, smul_smul, smul_smul]
      by_cases h0 : l₁ = 0
      · rw [h0, mul_zero, zero_mul]
      · rw [r1 h0, show n - 1 = n - 2 + 1 by omega, pow_add, mul_comm l₁])
    (by
      rw [smul_mul_smul_comm, hX.last_two, smul_smul, smul_smul]
      by_cases h0 : l₂ = 0
      · rw [h0, mul_zero, zero_mul]
      · rw [r2 h0, show n - 1 = n - 3 + 2 by omega, pow_add, mul_comm l₂])
    (fun k hk _ => by rw [smul_mul_smul_comm, hX.last_mul k hk, smul_zero])
    (by
      rw [smul_mul_smul_comm, hX.last_last, smul_smul, smul_smul]
      by_cases h0 : ω = 0
      · rw [h0, mul_zero, zero_mul]
      · rw [← r3 h0, mul_comm ω, pow_two])
    (fun i hi hin => Submodule.smul_mem _ _ (by rw [hE hin]; exact h.vec_mem_parity hi hin))
    (Submodule.smul_mem _ _ h.last_mem_parity)
  refine ⟨φ, hφP, fun k hk hkn => ?_, hφn⟩
  rw [hφ k hk hkn, hE hkn]

theorem mem_D_iff (h : Adm K n c p q l₁ l₂ ω s) {φ : (T).Alg ≃ₐ[K] (T).Alg} :
    φ ∈ D T ↔ φ ∈ superAut (T).parity ∧ ∃ a b : Kˣ,
      RelXY n l₁ l₂ ω s (Additive.ofMul a) (Additive.ofMul b) ∧ IsDiag φ (a : K) (b : K) := by
  have hn := h.hn
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := h2 1 le_rfl (by omega)
    obtain ⟨b, hb⟩ := h2 n (by omega) le_rfl
    obtain ⟨a', b', rfl, rfl, h3, h4⟩ := h.isDiag_of_apply ha hb
    exact ⟨h1, a', b', h4, h3⟩
  · rintro ⟨h1, a, b, -, h2⟩
    exact h2.mem_D h1

end Adm

end General

end SFil

/-! ### The statements for the superalgebras of (fs:thm:main) -/

/-- The relations (gs:eq:rel) between `x = deg e_1` and `y = deg e_n` for the superalgebra `r`. -/
def FilName.RelXY {K : Type*} [Field K] (r : FilName K) (n : ℕ) {G : Type*} [AddCommGroup G]
    (x y : G) : Prop := SFil.RelXY n r.l₁ r.l₂ r.om (r.idx n) x y

namespace SFil

open BasisPartition

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {r : FilName K} {G H : Type*}
  [AddCommGroup G] [AddCommGroup H]

/-- (gs:eq:rel), necessity: in a diagonal grading `deg e_k = k x` for `k ≤ N`, where `x = deg e_1`,
and `x`, `y = deg e_n` satisfy (gs:eq:rel). -/
theorem degrees_of_homogeneous (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} {x y : G} (hx : (r.table n).vec 1 ∈ Γ.comp x)
    (hy : (r.table n).vec n ∈ Γ.comp y) : HasDegrees Γ x y ∧ r.RelXY n x y := by
  have h := adm hn hr
  have hT := r.table_eq n
  unfold FilName.RelXY
  generalize r.table n = T at hT Γ hx hy ⊢
  subst hT
  exact h.of_homogeneous hx hy

theorem HasDegrees.relXY (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} {x y : G} (h : HasDegrees Γ x y) : r.RelXY n x y := by
  have h1 := h 1 le_rfl (by omega)
  have h2 := h n (by omega) le_rfl
  rw [deg_of_lt x y (by omega), one_nsmul] at h1
  rw [deg_last] at h2
  exact (degrees_of_homogeneous hn hr h1 h2).2

/-- (gs:eq:rel): the diagonal decomposition with `deg e_k = k x` (`k ≤ N`), `deg e_n = y` is a
grading iff `x`, `y` satisfy the relations. -/
theorem exists_grading_iff (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (x y : G) :
    (∃ Γ : Grading (r.table n).parity G, HasDegrees Γ x y) ↔ r.RelXY n x y := by
  refine ⟨fun ⟨Γ, h⟩ => h.relXY hn hr, fun hxy => ?_⟩
  have h := adm hn hr
  rw [r.table_eq n]
  exact exists_ext_grading hn h.lt hxy

/-- Every diagonal grading has degrees `deg e_k = k x` (`k ≤ N`), `deg e_n = y`. -/
theorem hasDegrees_of_isDiagonal (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} (h : Γ.IsDiagonal (r.table n).e) :
    ∃ x y, HasDegrees Γ x y := by
  obtain ⟨x, hx⟩ := h ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := h ⟨n - 1, by omega⟩
  rw [← Table.vec_succ] at hx hy
  simp only [zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hx hy
  exact ⟨x, y, (degrees_of_homogeneous hn hr hx hy).1⟩

/-- Two diagonal gradings are equivalent iff they define the same partition `Γ(d; *)` or `Γ(d; k)`
of the basis. -/
theorem Coded.equivalent_iff (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} {Γ' : Grading (r.table n).parity H} {d d' : ℕ}
    {o o' : Option ℕ} (hc : Coded Γ d o) (hc' : Coded Γ' d' o') :
    Γ.Equivalent Γ' ↔ d = d' ∧ o = o' :=
  hc.equivalent_iff_of_diag (aut_diag_ne_zero hn hr) hc'

/-- The diagonal automorphisms of `Z` (Section 5.6): they have the form `t_{a,b}`, and `t_{a,b}` is
an automorphism iff `a`, `b` satisfy the multiplicative form of (gs:eq:rel). -/
theorem mem_D_iff (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {φ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg} :
    φ ∈ D (r.table n) ↔ φ ∈ superAut (r.table n).parity ∧ ∃ a b : Kˣ,
      r.RelXY n (Additive.ofMul a) (Additive.ofMul b) ∧ IsDiag φ (a : K) (b : K) := by
  have h := adm hn hr
  have hT := r.table_eq n
  unfold FilName.RelXY
  generalize r.table n = T at hT φ ⊢
  subst hT
  exact h.mem_D_iff

theorem exists_isDiag (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) {a b : Kˣ}
    (hab : r.RelXY n (Additive.ofMul a) (Additive.ofMul b)) :
    ∃ φ ∈ superAut (r.table n).parity, IsDiag φ (a : K) (b : K) := by
  have h := adm hn hr
  rw [r.table_eq n]
  exact h.exists_isDiag hab

/-- `t_{a,b}` is an automorphism iff (gs:eq:rel) holds in the multiplicative form. -/
theorem exists_isDiag_iff (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (a b : Kˣ) :
    (∃ φ ∈ superAut (r.table n).parity, IsDiag φ (a : K) (b : K)) ↔
      r.RelXY n (Additive.ofMul a) (Additive.ofMul b) := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_, exists_isDiag hn hr⟩
  obtain ⟨-, a', b', h1, h2⟩ := (mem_D_iff hn hr).1 (h.mem_D hφ)
  obtain ⟨h3, h4⟩ := h.unique (by omega) h2
  rwa [Units.ext h3, Units.ext h4]

end SFil

end ZinbielGradings
