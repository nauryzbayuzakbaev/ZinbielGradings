import ZinbielGradings.Powers

/-!
# Algebras given by multiplication tables

One construction, `Table`, covers `NF_n` (g:def:nf), `F_1^n`, `F_2^n`, `F_3^n` (g:def:fil),
`NF^s_n` (g:def:nfs) and the superalgebras `E`, `A`, `B`, `C`, `D` (fs:def:list).
-/

open Module

namespace ZinbielGradings

/-- A multiplication table `e_i e_j = ∑ k, γ i j k • e_k` with the parities of the basis vectors.
The index `i : Fin n` corresponds to the vector `e_{i+1}`. -/
structure Table (K : Type*) (n : ℕ) where
  γ : Fin n → Fin n → Fin n → K
  par : Fin n → ZMod 2

/-- A table given by structure constants `μ i j k` and parities `p i` with indices from `1`. -/
def Table.ofNat {K : Type*} (n : ℕ) (μ : ℕ → ℕ → ℕ → K) (p : ℕ → ZMod 2) : Table K n where
  γ i j k := μ (i + 1) (j + 1) (k + 1)
  par i := p (i + 1)

/-- The vector space of the algebra with the table `T`. -/
def Table.Alg {K : Type*} {n : ℕ} (_ : Table K n) : Type _ := Fin n → K

namespace Table

variable {K : Type*} [Field K] {n : ℕ} (T : Table K n)

instance : AddCommGroup T.Alg := inferInstanceAs (AddCommGroup (Fin n → K))
instance : Module K T.Alg := inferInstanceAs (Module K (Fin n → K))
instance : Mul T.Alg := ⟨fun x y k => ∑ i, ∑ j, x i * y j * T.γ i j k⟩

theorem mul_apply (x y : T.Alg) (k : Fin n) :
    (x * y) k = ∑ i, ∑ j, x i * y j * T.γ i j k := rfl

theorem add_apply (x y : T.Alg) (k : Fin n) : (x + y) k = x k + y k := rfl
theorem zero_apply (k : Fin n) : (0 : T.Alg) k = 0 := rfl
theorem smul_apply (c : K) (x : T.Alg) (k : Fin n) : (c • x) k = c * x k := rfl

instance : NonUnitalNonAssocRing T.Alg where
  __ := (inferInstance : AddCommGroup T.Alg)
  left_distrib x y z := funext fun k => by
    simp only [mul_apply, add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib x y z := funext fun k => by
    simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul x := funext fun k => by simp [mul_apply, zero_apply]
  mul_zero x := funext fun k => by simp [mul_apply, zero_apply]

instance : IsScalarTower K T.Alg T.Alg := ⟨fun c x y => funext fun k => by
  simp only [smul_eq_mul, mul_apply, smul_apply, Finset.mul_sum, mul_assoc]⟩

instance : SMulCommClass K T.Alg T.Alg := ⟨fun c x y => funext fun k => by
  simp only [smul_eq_mul, mul_apply, smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring⟩

/-- The standard basis. -/
noncomputable def e : Basis (Fin n) K T.Alg := Pi.basisFun K (Fin n)

/-- The vector `e_k`, `1 ≤ k ≤ n`, with the numbering of the paper; `e_k = 0` for other `k`. -/
def vec (k : ℕ) : T.Alg := fun i => if (i : ℕ) + 1 = k then 1 else 0

theorem vec_succ (i : Fin n) : T.vec (i + 1) = T.e i := by
  rw [show T.e i = (Pi.single i 1 : Fin n → K) from Pi.basisFun_apply K (Fin n) i]
  funext j
  simp [vec, Pi.single_apply, Fin.ext_iff]

theorem vec_eq_zero {k : ℕ} (hk : k = 0 ∨ n < k) : T.vec k = 0 := by
  funext i
  have := i.isLt
  have h : ¬ (i : ℕ) + 1 = k := by omega
  simp [vec, h, zero_apply]

theorem ofNat_vec_mul_vec_apply (μ : ℕ → ℕ → ℕ → K) (p : ℕ → ZMod 2) (i j : ℕ) (k : Fin n) :
    ((ofNat n μ p).vec i * (ofNat n μ p).vec j) k =
      if 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then μ i j (k + 1) else 0 := by
  rw [mul_apply]
  split_ifs with h
  · obtain ⟨hi, hin, hj, hjn⟩ := h
    rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n),
      Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
    · simp [vec, ofNat, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
    · intro b _ hb
      have : ¬ (b : ℕ) + 1 = j := fun h => hb (Fin.ext (by simp; omega))
      simp [vec, this]
    · simp
    · intro a _ ha
      have : ¬ (a : ℕ) + 1 = i := fun h => ha (Fin.ext (by simp; omega))
      simp [vec, this]
    · simp
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have ha := a.isLt
    have hb := b.isLt
    by_cases h₁ : (a : ℕ) + 1 = i
    · have : ¬ (b : ℕ) + 1 = j := by omega
      simp [vec, this]
    · simp [vec, h₁]

/-- The parity given by the parities of the basis vectors. -/
def parity : ZMod 2 → Submodule K T.Alg := fun p =>
  { carrier := {x | ∀ i, T.par i ≠ p → x i = 0}
    add_mem' := fun hx hy i hi => by rw [add_apply, hx i hi, hy i hi, add_zero]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c x hx i hi => by rw [smul_apply, hx i hi, mul_zero] }

theorem parity_eq_span (p : ZMod 2) : T.parity p = Submodule.span K (T.e '' {i | T.par i = p}) := by
  ext x
  rw [T.e.mem_span_image]
  change (∀ i, T.par i ≠ p → x i = 0) ↔ _
  have h : ∀ i, T.e.repr x i = x i := fun i =>
    Pi.basisFun_repr (R := K) (η := Fin n) x i
  constructor
  · intro hx i hi
    by_contra hp
    exact Finsupp.mem_support_iff.1 hi ((h i).trans (hx i hp))
  · intro hx i hi
    by_contra h0
    exact hi (hx (Finsupp.mem_support_iff.2 ((h i).trans_ne h0)))

/-- To check the Zinbiel identity it is enough to check it on `e_1, …, e_n`. -/
theorem isZinbiel_of_vec (h : ∀ i j k, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → 1 ≤ k → k ≤ n →
    T.vec i * T.vec j * T.vec k =
      T.vec i * (T.vec j * T.vec k) + T.vec i * (T.vec k * T.vec j)) : IsZinbiel T.Alg := by
  refine isZinbielSuperalgebra_trivialParity_iff (K := K).1 ?_
  refine isZinbielSuperalgebra_of_basis isSuperalgebra_trivialParity T.e (fun _ => 0)
    (fun i => by simp [trivialParity]) fun i j k => ?_
  rw [show koszulSign 0 0 = 1 by decide, one_smul, ← T.vec_succ, ← T.vec_succ, ← T.vec_succ]
  exact h _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem span_vec_eq_top : Submodule.span K (T.vec '' Set.Icc 1 n) = ⊤ := by
  refine top_le_iff.1 ?_
  rw [← T.e.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i + 1, ⟨by omega, by omega⟩, T.vec_succ i⟩

theorem finrank_span_vec {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ n) :
    finrank K (Submodule.span K (T.vec '' Set.Icc k N)) = N + 1 - k := by
  let b : Fin (N + 1 - k) → T.Alg := fun t => T.e ⟨k + t - 1, by omega⟩
  have hb : LinearIndependent K b := T.e.linearIndependent.comp
    (fun t : Fin (N + 1 - k) => (⟨k + t - 1, by omega⟩ : Fin n)) fun s t h => by
      have := Fin.ext_iff.1 h
      simp only at this
      exact Fin.ext (by omega)
  have hbv : ∀ t, b t = T.vec (k + t) := fun t => by
    change T.e _ = _
    rw [← T.vec_succ]
    congr 1
    simp only
    omega
  have hr : Set.range b = T.vec '' Set.Icc k N := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨k + t, ⟨by omega, by omega⟩, (hbv t).symm⟩
    · rintro ⟨m, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨⟨m - k, by omega⟩, (hbv _).trans ?_⟩
      congr 1
      simp only
      omega
  rw [← hr, finrank_span_eq_card hb, Fintype.card_fin]

/-- The product of `T.Alg` and the span of some `e_j`, when it is spanned by `e_k, …, e_N`. -/
theorem map₂_top_span_vec (hn : 1 ≤ n) {S : Set ℕ} {k N : ℕ}
    (h₁ : ∀ i j, 1 ≤ i → i ≤ n → j ∈ S →
      T.vec i * T.vec j ∈ Submodule.span K (T.vec '' Set.Icc k N))
    (h₂ : ∀ m, k ≤ m → m ≤ N → ∃ j ∈ S, T.vec 1 * T.vec j = T.vec m) :
    Submodule.map₂ (LinearMap.mul K T.Alg) ⊤ (Submodule.span K (T.vec '' S)) =
      Submodule.span K (T.vec '' Set.Icc k N) := by
  rw [← T.span_vec_eq_top, Submodule.map₂_span_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact h₁ i j hi.1 hi.2 hj
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨j, hj, h⟩ := h₂ m hm.1 hm.2
    rw [← h]
    exact Submodule.subset_span ⟨_, ⟨1, ⟨le_rfl, hn⟩, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩

/-- The coordinate `c_k`, `1 ≤ k ≤ n`: the coefficient of `e_k`; `c_k = 0` for other `k`. -/
def coord (k : ℕ) : T.Alg →ₗ[K] K where
  toFun x := if h : 1 ≤ k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0
  map_add' x y := by split_ifs <;> simp [add_apply]
  map_smul' c x := by split_ifs <;> simp [smul_apply]

theorem coord_apply (k : ℕ) (x : T.Alg) :
    T.coord k x = if h : 1 ≤ k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0 := rfl

theorem coord_succ (x : T.Alg) (i : Fin n) : T.coord ((i : ℕ) + 1) x = x i := by
  have h : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨by omega, by have := i.isLt; omega⟩
  simp only [coord_apply, h, and_self, ↓reduceDIte, Nat.add_sub_cancel]

theorem coord_vec (k l : ℕ) : T.coord k (T.vec l) = if 1 ≤ k ∧ k ≤ n ∧ k = l then 1 else 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · have hk1 : k - 1 + 1 = k := by omega
    simp [coord_apply, h, vec, hk1]
  · simp only [coord_apply, h, ↓reduceDIte]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl

/-- A vector is determined by its coordinates `c_1, …, c_n`. -/
theorem ext_coord {x y : T.Alg} (h : ∀ k, 1 ≤ k → k ≤ n → T.coord k x = T.coord k y) : x = y := by
  funext i
  have := h ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)
  rwa [coord_succ, coord_succ] at this

/-- `x ∈ ⟨e_k | k ∈ S⟩` iff `c_k(x) = 0` for `k ∉ S`. -/
theorem mem_span_vec_iff (S : Set ℕ) (x : T.Alg) :
    x ∈ Submodule.span K (T.vec '' S) ↔ ∀ k, 1 ≤ k → k ≤ n → k ∉ S → T.coord k x = 0 := by
  have hspan : Submodule.span K (T.vec '' S) =
      Submodule.span K (T.e '' {i | (i : ℕ) + 1 ∈ S}) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, hk, rfl⟩
      by_cases h : 1 ≤ k ∧ k ≤ n
      · have := T.vec_succ ⟨k - 1, by omega⟩
        simp only [show k - 1 + 1 = k by omega] at this
        rw [this]
        exact Submodule.subset_span ⟨_, by simpa [show k - 1 + 1 = k by omega] using hk, rfl⟩
      · rw [T.vec_eq_zero (by omega)]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, hi, rfl⟩
      rw [← T.vec_succ]
      exact Submodule.subset_span ⟨_, hi, rfl⟩
  have hr : ∀ i, T.e.repr x i = x i := fun i => Pi.basisFun_repr (R := K) (η := Fin n) x i
  have hc : ∀ i : Fin n, T.coord ((i : ℕ) + 1) x = x i := fun i => T.coord_succ x i
  rw [hspan, T.e.mem_span_image]
  constructor
  · intro h k hk hkn hkS
    have := hc ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at this
    rw [this]
    by_contra h0
    have hm : (⟨k - 1, by omega⟩ : Fin n) ∈ (T.e.repr x).support :=
      Finsupp.mem_support_iff.2 (by rw [hr]; exact h0)
    exact hkS (by simpa [show k - 1 + 1 = k by omega] using h hm)
  · intro h i hi
    by_contra hS
    exact (Finsupp.mem_support_iff.1 hi) (by
      rw [hr, ← hc]; exact h _ (by omega) (by have := i.isLt; omega) hS)

theorem repr_e (x : T.Alg) (i : Fin n) : T.e.repr x i = T.coord ((i : ℕ) + 1) x := by
  rw [show T.e.repr x i = x i from Pi.basisFun_repr (R := K) (η := Fin n) x i, coord_succ]

theorem vec_eq_e {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : T.vec k = T.e ⟨k - 1, by omega⟩ := by
  rw [← T.vec_succ]
  congr 1
  simp only
  omega

/-- The diagonal automorphism `e_i ↦ a^{w_i} e_i` of a table that is homogeneous for the
weights `w`. -/
noncomputable def diagAut (w : Fin n → ℕ) (a : Kˣ)
    (hw : ∀ i j k, T.γ i j k ≠ 0 → w k = w i + w j) : T.Alg ≃ₐ[K] T.Alg :=
  let f : T.Alg ≃ₗ[K] T.Alg :=
    LinearEquiv.piCongrRight fun i : Fin n => LinearEquiv.smulOfUnit (a ^ w i)
  have hf : ∀ x i, f x i = (a : K) ^ w i * x i := fun x i => by
    change ((a ^ w i : Kˣ) : K) * x i = _
    rw [Units.val_pow_eq_pow_val]
  { f with
    map_mul' := fun x y => funext fun k => by
      change f (x * y) k = (f x * f y) k
      rw [hf, mul_apply, mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf, hf]
      by_cases h : T.γ i j k = 0
      · simp [h]
      · rw [hw i j k h, pow_add]
        ring
    map_smul' := f.map_smul }

theorem diagAut_apply (w : Fin n → ℕ) (a : Kˣ) (hw : ∀ i j k, T.γ i j k ≠ 0 → w k = w i + w j)
    (x : T.Alg) (i : Fin n) : T.diagAut w a hw x i = (a : K) ^ w i * x i := by
  change ((a ^ w i : Kˣ) : K) * x i = _
  rw [Units.val_pow_eq_pow_val]

end Table

variable (K : Type*) [Field K]

/-! ### Null-filiform algebras and superalgebras -/

/-- The constants of `e_i e_j = c(i, j) e_{i+j}` for `i + j ≤ N`, and `0` otherwise. -/
def chainCoeff (N : ℕ) (c : ℕ → ℕ → ℕ) (i j k : ℕ) : K :=
  if i + j = k ∧ k ≤ N then (c i j : K) else 0

/-- Definition (g:def:nf): the null-filiform Zinbiel algebra `NF_n`. -/
def NF (n : ℕ) : Table K n := .ofNat n (chainCoeff K n cNF) fun _ => 0

/-- Definition (g:def:nfs): the null-filiform Zinbiel superalgebra `NF^s_n`. -/
def NFs (n : ℕ) : Table K n := .ofNat n (chainCoeff K n cNFs) fun i => i

/-- Multiplication table in (g:def:nf); `e_{i+j} = 0` for `i + j > n`. -/
theorem NF_mul (n : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (NF K n).vec i * (NF K n).vec j = ((i + j - 1).choose j : K) • (NF K n).vec (i + j) := by
  funext k
  have := k.isLt
  rw [NF, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, chainCoeff, cNF]
  split_ifs <;> first | omega | simp

/-- Multiplication table in (g:def:nfs); `e_{i+j} = 0` for `i + j > n`. -/
theorem NFs_mul (n : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (NFs K n).vec i * (NFs K n).vec j = (cNFs i j : K) • (NFs K n).vec (i + j) := by
  funext k
  have := k.isLt
  rw [NFs, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, chainCoeff]
  split_ifs <;> first | omega | simp

/-- `NF_n` is an ordinary algebra: its odd part is zero. -/
theorem NF_parity (n : ℕ) : (NF K n).parity = trivialParity K (NF K n).Alg := by
  funext p
  ext x
  change (∀ i, (0 : ZMod 2) ≠ p → x i = 0) ↔ x ∈ trivialParity K (NF K n).Alg p
  by_cases h : p = 0
  · subst h; simp [trivialParity]
  · simp only [trivialParity, h, ite_false, Submodule.mem_bot, ne_eq, Ne.symm h, not_false_eq_true,
      forall_const]
    exact ⟨fun hx => funext hx, fun hx i => congrFun hx i⟩

/-- The binomial identity behind the Zinbiel identity in `NF_n`. -/
theorem cNF_zinbiel {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cNF i j * cNF (i + j) k = (cNF j k + cNF k j) * cNF i (j + k) := by
  obtain ⟨a, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have pascal : cNF (b + 1) k + cNF k (b + 1) = (b + 1 + k).choose k := by
    rw [cNF, cNF, show b + 1 + k - 1 = b + k by omega, show k + (b + 1) - 1 = b + k by omega,
      ← Nat.choose_symm_add, ← Nat.choose_succ_succ', show b + k + 1 = b + 1 + k by omega,
      Nat.choose_symm_add]
  have h := Nat.choose_mul (n := a + (b + 1) + k) (k := b + 1 + k) (s := k) (by omega)
  rw [show a + (b + 1) + k - k = a + (b + 1) by omega, show b + 1 + k - k = b + 1 by omega] at h
  rw [pascal, cNF, cNF, cNF, show a + 1 + (b + 1) - 1 = a + (b + 1) by omega,
    show a + 1 + (b + 1) + k - 1 = a + (b + 1) + k by omega,
    show a + 1 + (b + 1 + k) - 1 = a + (b + 1) + k by omega, mul_comm, ← h, mul_comm]

/-- `NF_n` is a Zinbiel algebra. -/
theorem NF_isZinbiel (n : ℕ) : IsZinbiel (NF K n).Alg := by
  refine Table.isZinbiel_of_vec _ fun i j k hi _ hj _ hk _ => ?_
  have hmul : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
      (NF K n).vec i * (NF K n).vec j = (cNF i j : K) • (NF K n).vec (i + j) := NF_mul K n
  rw [hmul hi hj, hmul hj hk, hmul hk hj, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    hmul (by omega) hk, hmul hi (by omega), hmul hi (by omega), add_comm k j, ← add_smul,
    smul_smul, smul_smul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, cNF_zinbiel hi hj,
    add_assoc]

/-- `NF_n` is null-filiform. -/
theorem NF_isNullFiliform (n : ℕ) (hn : 1 ≤ n) : IsNullFiliform K (NF K n).Alg n := by
  have hpow : ∀ k, 1 ≤ k → leftPow K (NF K n).Alg k =
      Submodule.span K ((NF K n).vec '' Set.Icc k n) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ((NF K n).span_vec_eq_top).symm
    | succ k hk ih =>
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      change Submodule.map₂ _ _ (leftPow K _ (k + 1)) = _
      rw [ih]
      refine Table.map₂_top_span_vec _ hn (fun i j hi _ hj => ?_) fun m hm hmn => ?_
      · rw [NF_mul K n hi (by have := hj.1; omega)]
        refine Submodule.smul_mem _ _ ?_
        by_cases h : i + j ≤ n
        · exact Submodule.subset_span ⟨i + j, ⟨by have := hj.1; omega, h⟩, rfl⟩
        · rw [Table.vec_eq_zero _ (Or.inr (by omega))]; exact Submodule.zero_mem _
      · refine ⟨m - 1, ⟨by omega, by omega⟩, ?_⟩
        rw [NF_mul K n le_rfl (by omega), show 1 + (m - 1) - 1 = m - 1 by omega, Nat.choose_self,
          Nat.cast_one, one_smul, show 1 + (m - 1) = m by omega]
  refine ⟨Module.Finite.of_basis (NF K n).e, ?_, fun k hk _ => ?_⟩
  · rw [finrank_eq_card_basis (NF K n).e, Fintype.card_fin]
  · rw [hpow k hk, Table.finrank_span_vec _ hk le_rfl]

/-! ### Extensions of a null-filiform algebra by one vector `e_n` -/

/-- The constants of an algebra with basis `e_1, …, e_n` in which `e_1, …, e_{n-1}` multiply by
`e_i e_j = c(i, j) e_{i+j}`, and the only other nonzero products are
`e_n e_1 = l₁ e_{n-1}`, `e_n e_2 = l₂ e_{n-1}`, `e_n e_n = ω e_s`. -/
def extCoeff (n : ℕ) (c : ℕ → ℕ → ℕ) (l₁ l₂ ω : K) (s i j k : ℕ) : K :=
  if i < n ∧ j < n then chainCoeff K (n - 1) c i j k
  else if i = n ∧ j = 1 ∧ k = n - 1 then l₁
  else if i = n ∧ j = 2 ∧ k = n - 1 then l₂
  else if i = n ∧ j = n ∧ k = s then ω
  else 0

/-- The table with constants `extCoeff`, parities `p i` for `i < n`, and `|e_n| = q`. -/
def extTable (n : ℕ) (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ) :
    Table K n :=
  .ofNat n (extCoeff K n c l₁ l₂ ω s) fun i => if i = n then q else p i

section ExtTable

variable {K} {n : ℕ} (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)

local notation "T" => extTable K n c p q l₁ l₂ ω s

theorem ext_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j < n) :
    (T).vec i * (T).vec j = (c i j : K) • (T).vec (i + j) := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, extCoeff, chainCoeff]
  split_ifs <;> first | omega | simp

theorem ext_mul_eq_zero {i j : ℕ} (hi : i < n) (_hj : j < n) (hij : n ≤ i + j) :
    (T).vec i * (T).vec j = 0 := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.zero_apply]
  simp only [extCoeff, chainCoeff]
  split_ifs <;> first | omega | rfl

theorem ext_mul_last {i : ℕ} (hi : i < n) : (T).vec i * (T).vec n = 0 := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.zero_apply]
  simp only [extCoeff, chainCoeff]
  split_ifs <;> (try simp only [true_and] at *) <;> omega

theorem ext_last_mul_one (hn : 4 ≤ n) : (T).vec n * (T).vec 1 = l₁ • (T).vec (n - 1) := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, extCoeff, chainCoeff]
  split_ifs <;> (try simp only [true_and] at *) <;> first | omega | simp

theorem ext_last_mul_two (hn : 4 ≤ n) : (T).vec n * (T).vec 2 = l₂ • (T).vec (n - 1) := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, extCoeff, chainCoeff]
  split_ifs <;> (try simp only [true_and] at *) <;> first | omega | simp

theorem ext_last_mul {j : ℕ} (hj : 3 ≤ j) (hjn : j < n) : (T).vec n * (T).vec j = 0 := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.zero_apply]
  simp only [extCoeff, chainCoeff]
  split_ifs <;> (try simp only [true_and] at *) <;> omega

theorem ext_last_mul_last (hn : 4 ≤ n) : (T).vec n * (T).vec n = ω • (T).vec s := by
  funext k
  have := k.isLt
  rw [extTable, Table.ofNat_vec_mul_vec_apply, Table.smul_apply]
  simp only [Table.vec, extCoeff, chainCoeff]
  split_ifs <;> (try simp only [true_and] at *) <;> first | omega | simp

/-- If `c(1, j) = 1` and `2 ≤ s ≤ n - 1`, then `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2`. -/
theorem ext_leftPow (hn : 4 ≤ n) (hc : ∀ j, 1 ≤ j → c 1 j = 1) (hs : 2 ≤ s) (hsn : s < n)
    {k : ℕ} (hk : 2 ≤ k) : leftPow K (T).Alg k =
      Submodule.span K ((T).vec '' Set.Icc k (n - 1)) := by
  have hone : ∀ m, 2 ≤ m → m ≤ n - 1 → (T).vec 1 * (T).vec (m - 1) = (T).vec m := by
    intro m hm hmn
    rw [ext_mul _ _ _ _ _ _ _ le_rfl (by omega) (by omega), hc _ (by omega), Nat.cast_one,
      one_smul, show 1 + (m - 1) = m by omega]
  have hmem : ∀ {k m : ℕ} (a : K), k ≤ m → m ≤ n - 1 →
      a • (T).vec m ∈ Submodule.span K ((T).vec '' Set.Icc k (n - 1)) := fun a h₁ h₂ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨h₁, h₂⟩, rfl⟩)
  induction k, hk using Nat.le_induction with
  | base =>
    change Submodule.map₂ _ _ ⊤ = _
    rw [← (T).span_vec_eq_top, (T).span_vec_eq_top]
    nth_rewrite 2 [← (T).span_vec_eq_top]
    refine Table.map₂_top_span_vec _ (by omega) (fun i j hi hin hj => ?_) fun m hm hmn =>
      ⟨m - 1, ⟨by omega, by omega⟩, hone m hm hmn⟩
    obtain ⟨hj, hjn⟩ := hj
    rcases hin.lt_or_eq with hin | rfl
    · rcases hjn.lt_or_eq with hjn | rfl
      · by_cases h : i + j < n
        · rw [ext_mul _ _ _ _ _ _ _ hi hj h]; exact hmem _ (by omega) (by omega)
        · rw [ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega)]; exact Submodule.zero_mem _
      · rw [ext_mul_last _ _ _ _ _ _ _ hin]; exact Submodule.zero_mem _
    · rcases hjn.lt_or_eq with hjn | rfl
      · obtain rfl | rfl | h : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
        · rw [ext_last_mul_one _ _ _ _ _ _ _ hn]; exact hmem _ (by omega) le_rfl
        · rw [ext_last_mul_two _ _ _ _ _ _ _ hn]; exact hmem _ (by omega) le_rfl
        · rw [ext_last_mul _ _ _ _ _ _ _ h hjn]; exact Submodule.zero_mem _
      · rw [ext_last_mul_last _ _ _ _ _ _ _ hn]; exact hmem _ hs (by omega)
  | succ k hk ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change Submodule.map₂ _ _ (leftPow K _ (k + 1)) = _
    rw [ih]
    refine Table.map₂_top_span_vec _ (by omega) (fun i j hi hin hj => ?_) fun m hm hmn =>
      ⟨m - 1, ⟨by omega, by omega⟩, hone m (by omega) hmn⟩
    obtain ⟨hj, hjn⟩ := hj
    rcases hin.lt_or_eq with hin | rfl
    · by_cases h : i + j < n
      · rw [ext_mul _ _ _ _ _ _ _ hi (by omega) h]; exact hmem _ (by omega) (by omega)
      · rw [ext_mul_eq_zero _ _ _ _ _ _ _ hin (by omega) (by omega)]
        exact Submodule.zero_mem _
    · obtain rfl | h : j = 2 ∨ 3 ≤ j := by omega
      · rw [ext_last_mul_two _ _ _ _ _ _ _ hn]; exact hmem _ (by omega) le_rfl
      · rw [ext_last_mul _ _ _ _ _ _ _ h (by omega)]; exact Submodule.zero_mem _

/-- If `c(1, j) = 1` and `2 ≤ s ≤ n - 1`, then the extended algebra is filiform. -/
theorem ext_isFiliform (hn : 4 ≤ n) (hc : ∀ j, 1 ≤ j → c 1 j = 1) (hs : 2 ≤ s) (hsn : s < n) :
    IsFiliform K (T).Alg n := by
  refine ⟨Module.Finite.of_basis (T).e, ?_, fun k hk _ => ?_⟩
  · rw [finrank_eq_card_basis (T).e, Fintype.card_fin]
  · rw [ext_leftPow _ _ _ _ _ _ _ hn hc hs hsn hk, Table.finrank_span_vec _ (by omega) (by omega)]
    omega

end ExtTable

/-- Definition (g:def:fil): `F_1^n`, for `n ≥ 4`. -/
def F1 (n : ℕ) : Table K n := extTable K n cNF (fun _ => 0) 0 0 0 0 (n - 1)

/-- Definition (g:def:fil): `F_2^n`, for `n ≥ 4`; `e_n e_1 = e_{n-1}`. -/
def F2 (n : ℕ) : Table K n := extTable K n cNF (fun _ => 0) 0 1 0 0 (n - 1)

/-- Definition (g:def:fil): `F_3^n`, for `n ≥ 4`; `e_n e_n = e_{n-1}`. -/
def F3 (n : ℕ) : Table K n := extTable K n cNF (fun _ => 0) 0 0 0 1 (n - 1)

/-- Definition (fs:def:list): `E^n_α`, for `n ≥ 5`; `e_1, …, e_{n-1}` are even, `e_n` is odd,
`e_n e_n = α e_{n-1}`. -/
def famE (n : ℕ) (α : K) : Table K n := extTable K n cNF (fun _ => 0) 1 0 0 α (n - 1)

/-- Definition (fs:def:list): `A^n_l`, for even `n ≥ 5`; `e_n` is even, `e_n e_1 = l e_{n-1}`. -/
def famA (n : ℕ) (l : K) : Table K n := extTable K n cNFs (fun i => i) 0 l 0 0 (n - 1)

/-- Definition (fs:def:list): `B^n_{l,ω}`, for odd `n ≥ 5`; `e_n` is even, `e_n e_2 = l e_{n-1}`,
`e_n e_n = ω e_{n-1}`. -/
def famB (n : ℕ) (l ω : K) : Table K n := extTable K n cNFs (fun i => i) 0 0 l ω (n - 1)

/-- Definition (fs:def:list): `C^n_{l,ω}`, for odd `n ≥ 5`; `e_n` is odd, `e_n e_1 = l e_{n-1}`,
`e_n e_n = ω e_{n-1}`. -/
def famC (n : ℕ) (l ω : K) : Table K n := extTable K n cNFs (fun i => i) 1 l 0 ω (n - 1)

/-- Definition (fs:def:list): `D^n_{l,ω}`, for even `n ≥ 5`; `e_n` is odd, `e_n e_2 = l e_{n-1}`,
`e_n e_n = ω e_{n-2}`. -/
def famD (n : ℕ) (l ω : K) : Table K n := extTable K n cNFs (fun i => i) 1 0 l ω (n - 2)

/-- The algebra with basis `e_1, …, e_n` in which `e_1, …, e_{n-1}` multiply as in `NF_{n-1}`,
`e_n e_1 = β e_{n-1}` and `e_n e_n = γ e_{n-1}` is a Zinbiel algebra. -/
theorem extNF_isZinbiel (n : ℕ) (hn : 4 ≤ n) (p : ℕ → ZMod 2) (q : ZMod 2) (β γ : K) :
    IsZinbiel (extTable K n cNF p q β 0 γ (n - 1)).Alg := by
  set T := extTable K n cNF p q β 0 γ (n - 1) with hT
  let W : ℕ → T.Alg := fun m => if m < n then T.vec m else 0
  have core : ∀ {i j}, 1 ≤ i → i < n → 1 ≤ j → j < n →
      T.vec i * T.vec j = (cNF i j : K) • W (i + j) := by
    intro i j hi hin hj hjn
    by_cases h : i + j < n
    · simp only [W, h, ite_true]; exact ext_mul _ _ _ _ _ _ _ hi hj h
    · simp only [W, h, ite_false, smul_zero]
      exact ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega)
  have WR : ∀ {m k}, 1 ≤ m → 1 ≤ k → k < n → W m * T.vec k = (cNF m k : K) • W (m + k) := by
    intro m k hm hk hkn
    by_cases h : m < n
    · rw [← core hm h hk hkn]; simp only [W, h, ite_true]
    · have h' : ¬ m + k < n := by omega
      simp only [W, h, h', ite_false, zero_mul, smul_zero]
  have WL : ∀ {i m}, 1 ≤ i → i < n → 1 ≤ m → T.vec i * W m = (cNF i m : K) • W (i + m) := by
    intro i m hi hin hm
    by_cases h : m < n
    · rw [← core hi hin hm h]; simp only [W, h, ite_true]
    · have h' : ¬ i + m < n := by omega
      simp only [W, h, h', ite_false, mul_zero, smul_zero]
  have vf : ∀ {i}, i < n → T.vec i * T.vec n = 0 := fun h => ext_mul_last _ _ _ _ _ _ _ h
  have fv2 : ∀ {j}, 2 ≤ j → j < n → T.vec n * T.vec j = 0 := by
    intro j hj hjn
    rcases hj.eq_or_lt with rfl | hj
    · exact (ext_last_mul_two _ _ _ _ _ _ _ hn).trans (zero_smul _ _)
    · exact ext_last_mul _ _ _ _ _ _ _ hj hjn
  have fv : ∀ {j}, 1 ≤ j → j < n → ∃ a : K, T.vec n * T.vec j = a • T.vec (n - 1) := by
    intro j hj hjn
    rcases hj.eq_or_lt with rfl | hj
    · exact ⟨β, ext_last_mul_one _ _ _ _ _ _ _ hn⟩
    · exact ⟨0, by rw [fv2 hj hjn, zero_smul]⟩
  have ff : T.vec n * T.vec n = γ • T.vec (n - 1) := ext_last_mul_last _ _ _ _ _ _ _ hn
  have vN : ∀ {i}, 1 ≤ i → i ≤ n → T.vec i * T.vec (n - 1) = 0 := by
    intro i hi hin
    rcases hin.lt_or_eq with hin | rfl
    · exact ext_mul_eq_zero _ _ _ _ _ _ _ hin (by omega) (by omega)
    · exact fv2 (by omega) (by omega)
  have Nv : ∀ {i}, 1 ≤ i → i ≤ n → T.vec (n - 1) * T.vec i = 0 := by
    intro i hi hin
    rcases hin.lt_or_eq with hin | rfl
    · exact ext_mul_eq_zero _ _ _ _ _ _ _ (by omega) hin (by omega)
    · exact vf (by omega)
  have fW : ∀ {m}, 2 ≤ m → T.vec n * W m = 0 := by
    intro m hm
    by_cases h : m < n
    · simp only [W, h, ite_true]; exact fv2 hm h
    · simp only [W, h, ite_false, mul_zero]
  have Wf : ∀ {m}, W m * T.vec n = 0 := by
    intro m
    by_cases h : m < n
    · simp only [W, h, ite_true]; exact vf h
    · simp only [W, h, ite_false, zero_mul]
  refine Table.isZinbiel_of_vec _ fun i j k hi hin hj hjn hk hkn => ?_
  rcases hin.lt_or_eq with hin' | rfl <;> rcases hjn.lt_or_eq with hjn' | rfl <;>
    rcases hkn.lt_or_eq with hkn' | rfl
  · rw [core hi hin' hj hjn', core hj hjn' hk hkn', core hk hkn' hj hjn', smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, WR (by omega) hk hkn', WL hi hin' (by omega),
      WL hi hin' (by omega), add_comm k j, ← add_smul, smul_smul, smul_smul, ← Nat.cast_add,
      ← Nat.cast_mul, ← Nat.cast_mul, cNF_zinbiel hi hj, add_assoc]
  · obtain ⟨a, ha⟩ := fv hj hjn'
    rw [core hi hin' hj hjn', smul_mul_assoc, Wf, vf hjn', ha, mul_smul_comm, vN hi hin]
    simp
  · obtain ⟨a, ha⟩ := fv hk hkn'
    rw [vf hin', vf hkn', ha, mul_smul_comm, vN hi hin]
    simp
  · rw [vf hin', ff, mul_smul_comm, vN hi hin]
    simp
  · obtain ⟨a, ha⟩ := fv hj hjn'
    rw [ha, core hj hjn' hk hkn', core hk hkn' hj hjn', smul_mul_assoc, Nv hk hkn, mul_smul_comm,
      mul_smul_comm, fW (by omega), fW (by omega)]
    simp
  · obtain ⟨a, ha⟩ := fv hj hjn'
    rw [ha, vf hjn', smul_mul_assoc, mul_smul_comm, Nv hk hkn, vN hi hin]
    simp
  · obtain ⟨a, ha⟩ := fv hk hkn'
    rw [ff, ha, vf hkn', smul_mul_assoc, mul_smul_comm, Nv hk hkn, vN hi hin]
    simp
  · rw [ff, smul_mul_assoc, mul_smul_comm, Nv hi hin, vN hi hin]
    simp

theorem cNF_one (j : ℕ) : cNF 1 j = 1 := by
  rw [cNF, show 1 + j - 1 = j by omega, Nat.choose_self]

/-- `F_1^n`, `F_2^n`, `F_3^n` are Zinbiel algebras. -/
theorem F1_isZinbiel (n : ℕ) (hn : 4 ≤ n) : IsZinbiel (F1 K n).Alg := by
  exact extNF_isZinbiel K n hn _ _ _ _

theorem F2_isZinbiel (n : ℕ) (hn : 4 ≤ n) : IsZinbiel (F2 K n).Alg := by
  exact extNF_isZinbiel K n hn _ _ _ _

theorem F3_isZinbiel (n : ℕ) (hn : 4 ≤ n) : IsZinbiel (F3 K n).Alg := by
  exact extNF_isZinbiel K n hn _ _ _ _

/-- `F_1^n`, `F_2^n`, `F_3^n` are filiform. -/
theorem F1_isFiliform (n : ℕ) (hn : 4 ≤ n) : IsFiliform K (F1 K n).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ hn (fun j _ => cNF_one j) (by omega) (by omega)

theorem F2_isFiliform (n : ℕ) (hn : 4 ≤ n) : IsFiliform K (F2 K n).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ hn (fun j _ => cNF_one j) (by omega) (by omega)

theorem F3_isFiliform (n : ℕ) (hn : 4 ≤ n) : IsFiliform K (F3 K n).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ hn (fun j _ => cNF_one j) (by omega) (by omega)

end ZinbielGradings
