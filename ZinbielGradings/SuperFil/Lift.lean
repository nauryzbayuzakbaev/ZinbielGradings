import ZinbielGradings.SuperFil.Graded

/-!
# Lifting to the superalgebra (Section 5.4)

Lemma (fs:lem:normal) and Proposition (fs:prop:lift).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

/-! ### Bases consisting of a chain and one more vector -/

/-- If `ℓ_k(x) ∉ Z^{k+1}` for `1 ≤ k ≤ n - 1`, then `Z^k = ⟨ℓ_k(x), …, ℓ_{n-1}(x)⟩` for `k ≥ 2`. -/
theorem leftPow_eq_span_chain (hA : IsFiliform K A n) (hn : 2 ≤ n) {x : A}
    (hx : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ∉ leftPow K A (k + 1)) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K A k = Submodule.span K (lpow x '' Set.Icc k (n - 1)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction hd : n - k using Nat.strong_induction_on generalizing k with
    | _ d ih =>
    by_cases hkn : k ≤ n - 1
    · intro w hw
      obtain ⟨c, hc⟩ := Filtration.exists_smul_sub_mem hA hk hkn (lpow_mem_leftPow x (by omega))
        (hx k (by omega) hkn) hw
      have h1 := ih (n - (k + 1)) (by omega) (by omega : 2 ≤ k + 1) rfl hc
      rw [← sub_add_cancel w (c • lpow x k)]
      refine add_mem (Submodule.span_mono (Set.image_mono fun m hm => ?_) h1)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ⟨le_rfl, hkn⟩, rfl⟩))
      exact ⟨by have := hm.1; omega, hm.2⟩
    · rw [Filtration.leftPow_eq_bot hA hn (by omega)]
      exact bot_le
  · rintro _ ⟨m, hm, rfl⟩
    exact leftPow_anti (by omega) hm.1 (lpow_mem_leftPow x (by have := hm.1; omega))

theorem lpow_eq_zero_of_le (hA : IsFiliform K A n) (hn : 2 ≤ n) (x : A) {k : ℕ} (hk : n ≤ k) :
    lpow x k = 0 := by
  have := lpow_mem_leftPow (K := K) x (by omega : 1 ≤ k)
  rwa [Filtration.leftPow_eq_bot hA hn hk, Submodule.mem_bot] at this

/-- `ℓ_1(x), …, ℓ_{n-1}(x), f` is a basis if `Z = K x + K f + Z²`. -/
theorem exists_basis_of_chain (hA : IsFiliform K A n) (hn : 2 ≤ n) {x f : A}
    (hx : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ∉ leftPow K A (k + 1))
    (hxf : ⊤ ≤ Submodule.span K {x, f} ⊔ leftPow K A 2) :
    ∃ b : Basis (Fin n) K A, ∀ i : Fin n,
      b i = if (i : ℕ) + 1 = n then f else lpow x ((i : ℕ) + 1) := by
  let b : Fin n → A := fun i => if (i : ℕ) + 1 = n then f else lpow x ((i : ℕ) + 1)
  have hl : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ∈ Submodule.span K (Set.range b) := by
    intro k hk hkn
    refine Submodule.subset_span ⟨⟨k - 1, by omega⟩, ?_⟩
    simp only [b, show k - 1 + 1 = k by omega]
    exact ite_eq_right (by omega)
  have htop : ⊤ ≤ Submodule.span K (Set.range b) := by
    refine hxf.trans (sup_le (Submodule.span_le.2 ?_) ?_)
    · intro v hv
      rcases hv with hv | hv
      · rw [hv]; exact hl 1 le_rfl (by omega)
      · rw [hv]
        refine Submodule.subset_span ⟨⟨n - 1, by omega⟩, ?_⟩
        simp only [b, show n - 1 + 1 = n by omega]
        exact ite_eq_left trivial
    · rw [leftPow_eq_span_chain hA hn hx le_rfl, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact hl k (by have := hk.1; omega) hk.2
  exact ⟨basisOfTopLeSpanOfCardEqFinrank b htop (by rw [Fintype.card_fin, hA.finrank_eq]),
    fun i => by simp [b]⟩

/-- The coordinates with respect to a basis `E_1, …, E_{n-1}, f`. -/
theorem exists_coords {E : ℕ → A} {f : A} (b : Basis (Fin n) K A)
    (hb : ∀ i : Fin n, b i = if (i : ℕ) + 1 = n then f else E ((i : ℕ) + 1))
    (h0 : ∀ k, n ≤ k → E k = 0) : ∃ c : ℕ → A →ₗ[K] K,
      (∀ k m, 1 ≤ k → k < n → 1 ≤ m → c k (E m) = if k = m then 1 else 0) ∧
      ∀ w ∈ Submodule.span K (E '' Set.Icc 1 (n - 1)),
        w = ∑ i ∈ Finset.Icc 1 (n - 1), c i w • E i := by
  let c : ℕ → A →ₗ[K] K := fun k => if h : k - 1 < n then b.coord ⟨k - 1, h⟩ else 0
  have hc : ∀ k m, 1 ≤ k → k < n → 1 ≤ m → c k (E m) = if k = m then 1 else 0 := by
    intro k m hk hkn hm
    have hk' : k - 1 < n := by omega
    simp only [c, hk', dite_true]
    by_cases hmn : m < n
    · have : E m = b ⟨m - 1, by omega⟩ := by
        rw [hb]
        simp only [show m - 1 + 1 = m by omega]
        exact (ite_eq_right (by omega)).symm
      rw [this, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      simp only [Fin.mk.injEq]
      split_ifs <;> first | rfl | omega
    · rw [h0 m (by omega), map_zero, ite_eq_right (by omega)]
  refine ⟨c, hc, fun w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m, hm, rfl⟩ := hw
    have h1 := hm.1
    have h2 := hm.2
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.2 hm)]
    · rw [hc m m h1 (by omega) h1, ite_eq_left rfl, one_smul]
    · intro i hi him
      rw [Finset.mem_Icc] at hi
      rw [hc i m hi.1 (by omega) h1, ite_eq_right him, zero_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← hx]

/-- If `u` and `u + b v` have the same parity and `v ≠ 0` has the other one, then `b = 0`. -/
theorem eq_zero_of_parity (hP : IsSuperalgebra P) {i j : ZMod 2} (hij : i ≠ j) {u v : A} {b : K}
    (hv0 : v ≠ 0) (hu : u ∈ P i) (hv : v ∈ P j) (h : u + b • v ∈ P i) : b = 0 := by
  by_contra hb
  have h1 : b • v ∈ P i := by simpa using sub_mem h hu
  exact hij (hP.degree_unique (smul_ne_zero hb hv0) h1 (Submodule.smul_mem _ _ hv))

theorem koszulSign_comm (i j : ZMod 2) : koszulSign i j = koszulSign j i := by
  revert i j; decide

theorem koszulSign_mul_self (i j : ZMod 2) : koszulSign i j * koszulSign i j = 1 := by
  revert i j; decide

/-- The hypotheses of Lemma (fs:lem:normal), with `N = n - 1`: `Z` has a basis `e_1, …, e_N, f` of
homogeneous elements with `e_1` odd, `e_{k+1} = e_1 e_k`, i.e. `e_k = ℓ_k(e_1)`, `e_1 e_N = 0`,
`ZZ ⊆ ⟨e_1, …, e_N⟩` and `e_1 f = 0`; `q` is the parity of `f`. -/
structure NormalBasis (P : ZMod 2 → Submodule K A) (n : ℕ) (q : ZMod 2) (e₁ f : A) : Prop where
  odd : e₁ ∈ P 1
  mem : f ∈ P q
  basis : ∃ b : Basis (Fin n) K A, ∀ i : Fin n,
    b i = if (i : ℕ) + 1 = n then f else lpow e₁ ((i : ℕ) + 1)
  top : e₁ * lpow e₁ (n - 1) = 0
  mul_mem : ∀ a b : A, a * b ∈ Submodule.span K (lpow e₁ '' Set.Icc 1 (n - 1))
  mul_last : e₁ * f = 0

/-- The conclusions of Lemma (fs:lem:normal) that do not depend on the parities. -/
theorem NormalBasis.core [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P) {q : ZMod 2}
    {e₁ f : A} (h : NormalBasis P n q e₁ f) :
    (∀ k, n ≤ k → lpow e₁ k = 0) ∧ lpow e₁ (n - 1) ≠ 0 ∧ lpow e₁ (n - 2) ≠ 0 ∧
      (∀ k, lpow e₁ k * f = 0) ∧ (∀ k, 3 ≤ k → f * lpow e₁ k = 0) ∧
      (∃ l : K, f * e₁ = l • lpow e₁ (n - 1)) ∧ (∃ l : K, f * lpow e₁ 2 = l • lpow e₁ (n - 1)) ∧
      (q = 0 → ∃ ω : K, f * f = ω • lpow e₁ (n - 1)) ∧
      (∃ ω ω' : K, f * f = ω • lpow e₁ (n - 2) + ω' • lpow e₁ (n - 1)) := by
  have hS := hP.isSuperalgebra
  have hE0 : ∀ k, n ≤ k → lpow e₁ k = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have := lpow_succ e₁ (k := n - 1) (by omega)
      rw [h.top, show n - 1 + 1 = n by omega] at this
      exact this
    | succ k hk ih => rw [lpow_succ e₁ (by omega), ih, mul_zero]
  obtain ⟨b, hb⟩ := h.basis
  obtain ⟨c, hc, hsum⟩ := exists_coords (E := lpow e₁) b hb hE0
  have hne : ∀ k, 1 ≤ k → k < n → lpow e₁ k ≠ 0 := fun k hk hkn h0 => by
    have := hc k k hk hkn hk
    rw [h0, map_zero, ite_eq_left rfl] at this
    exact zero_ne_one this
  have hpar : ∀ {m : ℕ}, 1 ≤ m → lpow e₁ m ∈ P (m : ZMod 2) := fun hm => by
    simpa using lpow_mem hS h.odd hm
  have hE : ∀ {i j}, 1 ≤ i → 1 ≤ j → lpow e₁ i * lpow e₁ j = (cNFs i j : K) • lpow e₁ (i + j) :=
    fun hi hj => lpow_mul_lpow_of_odd hP h.odd hi hj
  -- the kernel of the left multiplication by `e_1`
  have hker : ∀ w ∈ Submodule.span K (lpow e₁ '' Set.Icc 1 (n - 1)), e₁ * w = 0 →
      ∃ a : K, w = a • lpow e₁ (n - 1) := by
    intro w hw h0
    have hcw : ∀ i, 1 ≤ i → i < n - 1 → c i w = 0 := by
      intro i hi hin
      have h1 := congrArg (c (i + 1)) h0
      rw [hsum w hw, Finset.mul_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem i
        (Finset.mem_Icc.2 ⟨hi, hin.le⟩), mul_smul_comm, ← lpow_succ e₁ hi, map_smul,
        hc _ _ (by omega) (by omega) (by omega), ite_eq_left rfl, smul_eq_mul, mul_one] at h1
      · exact h1
      · intro j hj hji
        rw [Finset.mem_Icc] at hj
        rw [mul_smul_comm, ← lpow_succ e₁ hj.1, map_smul, hc _ _ (by omega) (by omega) (by omega),
          ite_eq_right (by omega), smul_zero]
    refine ⟨c (n - 1) w, ?_⟩
    conv_lhs => rw [hsum w hw]
    refine Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      fun i hi hin => ?_
    rw [Finset.mem_Icc] at hi
    rw [hcw i hi.1 (by omega), zero_smul]
  -- Step 1
  have hstar : ∀ j, 1 ≤ j → e₁ * (f * lpow e₁ j +
      koszulSign q (j : ZMod 2) • (lpow e₁ j * f)) = 0 := by
    intro j hj
    have := hP.zinbiel h.odd h.mem (hpar hj)
    rw [h.mul_last, zero_mul] at this
    rw [mul_add, mul_smul_comm]
    exact this.symm
  have hEf : ∀ k, lpow e₁ k * f = 0 := by
    intro k
    obtain rfl | rfl | ⟨m, hm, rfl⟩ : k = 0 ∨ k = 1 ∨ ∃ m, 1 ≤ m ∧ k = m + 1 := by
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨k + 1, by omega, rfl⟩)
    · exact zero_mul f
    · exact h.mul_last
    · have h1 := hP.zinbiel h.odd (hpar hm) h.mem
      rw [← lpow_succ e₁ hm] at h1
      have h2 := hstar m hm
      rw [h1, koszulSign_comm]
      have h3 := congrArg (koszulSign q (m : ZMod 2) • ·) h2
      simp only [mul_add, mul_smul_comm, smul_add, smul_smul, koszulSign_mul_self, one_smul,
        smul_zero] at h3
      rw [add_comm]
      exact h3
  have hfE : ∀ j, 1 ≤ j → ∃ a : K, f * lpow e₁ j = a • lpow e₁ (n - 1) := by
    intro j hj
    refine hker _ (h.mul_mem _ _) ?_
    have := hstar j hj
    rwa [hEf, smul_zero, add_zero] at this
  -- Step 2
  have hf3 : ∀ k, 3 ≤ k → f * lpow e₁ k = 0 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ k = j + 2 := ⟨k - 2, by omega, by omega⟩
    have h1 := hP.zinbiel h.mem (hpar (m := 2) (by omega)) (hpar hj)
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    obtain ⟨a, ha⟩ := hfE 2 (by omega)
    rw [h2, Filtration.koszulSign_zero_left, one_smul, ha, smul_mul_assoc, hE (by omega) hj,
      hE0 (n - 1 + j) (by omega), smul_zero, smul_zero, hE (by omega) hj, hE hj (by omega),
      mul_smul_comm, mul_smul_comm, add_comm 2 j, ← add_smul, ← Nat.cast_add, cNFs_two hj] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
  refine ⟨hE0, hne _ (by omega) (by omega), hne _ (by omega) (by omega), hEf, hf3,
    hfE 1 le_rfl, hfE 2 (by omega), fun hq => ?_, ?_⟩
  · -- Step 3, `f` even
    subst hq
    refine hker _ (h.mul_mem _ _) ?_
    have h1 := hP.zinbiel h.odd h.mem h.mem
    rw [h.mul_last, zero_mul, Filtration.koszulSign_zero_left, one_smul, ← two_smul K] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left two_ne_zero
  · have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases h01 q with rfl | rfl
    · have h1 := hP.zinbiel h.odd h.mem h.mem
      rw [h.mul_last, zero_mul, Filtration.koszulSign_zero_left, one_smul, ← two_smul K] at h1
      obtain ⟨a, ha⟩ := hker _ (h.mul_mem f f)
        ((smul_eq_zero.1 h1.symm).resolve_left two_ne_zero)
      exact ⟨0, a, by rw [ha, zero_smul, zero_add]⟩
    · -- Step 3, `f` odd
      have hw := h.mul_mem f f
      have h1 := hP.zinbiel h.mem h.mem (hpar (m := 2) (by omega))
      obtain ⟨a, ha⟩ := hfE 2 (by omega)
      rw [hEf, mul_zero, smul_zero, add_zero, ha, mul_smul_comm, hf3 _ (by omega),
        smul_zero] at h1
      have hcw : ∀ i, 1 ≤ i → i < n - 2 → c i (f * f) = 0 := by
        intro i hi hin
        have h2 := congrArg (c (i + 2)) h1
        rw [hsum _ hw, Finset.sum_mul, map_sum, map_zero, Finset.sum_eq_single_of_mem i
          (Finset.mem_Icc.2 ⟨hi, by omega⟩), smul_mul_assoc, hE hi (by omega), map_smul, map_smul,
          hc _ _ (by omega) (by omega) (by omega), ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
          mul_one] at h2
        · refine (mul_eq_zero.1 h2).resolve_right (Nat.cast_ne_zero.2 ?_)
          rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
          · have := cNFs_even_even m 1 (by omega) le_rfl
            rw [mul_one] at this
            rw [this, show m + 1 - 1 = m by omega, Nat.choose_one_right]
            omega
          · have := cNFs_odd_even' m 1 le_rfl
            rw [mul_one] at this
            rw [this, Nat.choose_one_right]
            omega
        · intro j hj hji
          rw [Finset.mem_Icc] at hj
          rw [smul_mul_assoc, hE hj.1 (by omega), map_smul, map_smul,
            hc _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), smul_zero, smul_zero]
      refine ⟨c (n - 2) (f * f), c (n - 1) (f * f), ?_⟩
      conv_lhs => rw [hsum _ hw]
      rw [← Finset.sum_subset (s₁ := {n - 2, n - 1})]
      · rw [Finset.sum_pair (by omega)]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_Icc.2 (by omega)
      · intro i hi hi'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rw [Finset.mem_Icc] at hi
        rw [hcw i hi.1 (by omega), zero_smul]

/-- Lemma (fs:lem:normal), the products of the `e_k` and the products `e_k f`, `f e_k`, `k ≥ 3`. -/
theorem normal_products [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P) {q : ZMod 2}
    {e₁ f : A} (h : NormalBasis P n q e₁ f) :
    (∀ i j, 1 ≤ i → 1 ≤ j → lpow e₁ i * lpow e₁ j = (cNFs i j : K) • lpow e₁ (i + j)) ∧
      (∀ k, n ≤ k → lpow e₁ k = 0) ∧ (∀ k, lpow e₁ k * f = 0) ∧
      ∀ k, 3 ≤ k → f * lpow e₁ k = 0 := by
  obtain ⟨h0, -, -, h1, h2, -⟩ := h.core hn hP
  exact ⟨fun i j hi hj => lpow_mul_lpow_of_odd hP h.odd hi hj, h0, h1, h2⟩

theorem NormalBasis.lpow_mem (hP : IsZinbielSuperalgebra P) {q : ZMod 2} {e₁ f : A}
    (h : NormalBasis P n q e₁ f) {m : ℕ} (hm : 1 ≤ m) : lpow e₁ m ∈ P (m : ZMod 2) := by
  simpa using ZinbielGradings.lpow_mem hP.isSuperalgebra h.odd hm

/-- If `l • v ∈ P i` and `v ≠ 0` has the other parity, then `l = 0`. -/
theorem smul_eq_zero_of_parity (hP : IsZinbielSuperalgebra P) {i j : ZMod 2} (hij : i ≠ j) {v w : A}
    {l : K} (hv0 : v ≠ 0) (hv : v ∈ P j) (hw : w ∈ P i) (h : w = l • v) : l = 0 :=
  eq_zero_of_parity hP.isSuperalgebra hij hv0 (Submodule.zero_mem (P i)) hv
    (by rw [zero_add, ← h]; exact hw)

/-- Lemma (fs:lem:normal), (A): `f` even, `N` odd. -/
theorem normal_A [CharZero K] (hn : 5 ≤ n) (hp : Even n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 0 e₁ f) : ∃ l : K,
      f * e₁ = l • lpow e₁ (n - 1) ∧ f * lpow e₁ 2 = 0 ∧ f * f = 0 := by
  obtain ⟨-, hN, -, -, -, ⟨l, hl⟩, ⟨l', hl'⟩, hω, -⟩ := h.core hn hP
  obtain ⟨ω, hω⟩ := hω rfl
  have hNP := h.lpow_mem hP (m := n - 1) (by omega)
  rw [natCast_zmod2_of_odd (odd_pred_of_even hn hp)] at hNP
  have h2 := hP.isSuperalgebra.mul_mem h.mem (h.lpow_mem hP (m := 2) (by omega))
  have h3 := hP.isSuperalgebra.mul_mem h.mem h.mem
  have e1 := smul_eq_zero_of_parity hP (by decide) hN hNP h2 hl'
  have e2 := smul_eq_zero_of_parity hP (by decide) hN hNP h3 hω
  exact ⟨l, hl, by rw [hl', e1, zero_smul], by rw [hω, e2, zero_smul]⟩

/-- Lemma (fs:lem:normal), (B): `f` even, `N` even. -/
theorem normal_B [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 0 e₁ f) : ∃ l ω : K,
      f * e₁ = 0 ∧ f * lpow e₁ 2 = l • lpow e₁ (n - 1) ∧ f * f = ω • lpow e₁ (n - 1) := by
  obtain ⟨-, hN, -, -, -, ⟨l, hl⟩, ⟨l', hl'⟩, hω, -⟩ := h.core hn hP
  obtain ⟨ω, hω⟩ := hω rfl
  have hNP := h.lpow_mem hP (m := n - 1) (by omega)
  rw [natCast_zmod2_of_even (even_pred_of_odd hp)] at hNP
  have h2 := hP.isSuperalgebra.mul_mem h.mem h.odd
  have e1 := smul_eq_zero_of_parity hP (by decide) hN hNP h2 hl
  exact ⟨l', ω, by rw [hl, e1, zero_smul], hl', hω⟩

/-- Lemma (fs:lem:normal), (C): `f` odd, `N` even. -/
theorem normal_C [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 1 e₁ f) : ∃ l ω : K,
      f * e₁ = l • lpow e₁ (n - 1) ∧ f * lpow e₁ 2 = 0 ∧ f * f = ω • lpow e₁ (n - 1) := by
  obtain ⟨-, hN, hN', -, -, ⟨l, hl⟩, ⟨l', hl'⟩, -, ω, ω', hω⟩ := h.core hn hP
  have hNP := h.lpow_mem hP (m := n - 1) (by omega)
  rw [natCast_zmod2_of_even (even_pred_of_odd hp)] at hNP
  have hNP' := h.lpow_mem hP (m := n - 2) (by omega)
  rw [natCast_zmod2_of_odd (by rw [Nat.odd_iff] at hp ⊢; omega)] at hNP'
  have h2 := hP.isSuperalgebra.mul_mem h.mem (h.lpow_mem hP (m := 2) (by omega))
  have h3 := hP.isSuperalgebra.mul_mem h.mem h.mem
  have e1 := smul_eq_zero_of_parity hP (by decide) hN hNP h2 hl'
  rw [show (1 : ZMod 2) + 1 = 0 by decide, hω, add_comm] at h3
  have e2 := eq_zero_of_parity hP.isSuperalgebra (by decide) hN' (Submodule.smul_mem _ ω' hNP)
    hNP' h3
  exact ⟨l, ω', hl, by rw [hl', e1, zero_smul], by rw [hω, e2, zero_smul, zero_add]⟩

/-- Lemma (fs:lem:normal), (D): `f` odd, `N` odd. -/
theorem normal_D [CharZero K] (hn : 5 ≤ n) (hp : Even n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 1 e₁ f) : ∃ l ω : K,
      f * e₁ = 0 ∧ f * lpow e₁ 2 = l • lpow e₁ (n - 1) ∧ f * f = ω • lpow e₁ (n - 2) := by
  obtain ⟨-, hN, hN', -, -, ⟨l, hl⟩, ⟨l', hl'⟩, -, ω, ω', hω⟩ := h.core hn hP
  have hNP := h.lpow_mem hP (m := n - 1) (by omega)
  rw [natCast_zmod2_of_odd (odd_pred_of_even hn hp)] at hNP
  have hNP' := h.lpow_mem hP (m := n - 2) (by omega)
  rw [natCast_zmod2_of_even (by rw [Nat.even_iff] at hp ⊢; omega)] at hNP'
  have h2 := hP.isSuperalgebra.mul_mem h.mem h.odd
  have h3 := hP.isSuperalgebra.mul_mem h.mem h.mem
  have e1 := smul_eq_zero_of_parity hP (by decide) hN hNP h2 hl
  rw [show (1 : ZMod 2) + 1 = 0 by decide, hω] at h3
  have e2 := eq_zero_of_parity hP.isSuperalgebra (by decide) hN (Submodule.smul_mem _ ω hNP')
    hNP h3
  exact ⟨l', ω, by rw [hl, e1, zero_smul], hl', by rw [hω, e2, zero_smul, add_zero]⟩

/-- A superalgebra with a basis as in Lemma (fs:lem:normal) and the products `f e_1`, `f e_2`, `ff`
given is isomorphic to the corresponding extension of `NF^s_{n-1}`. -/
theorem NormalBasis.exists_iso [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P)
    {q : ZMod 2} {e₁ f : A} (h : NormalBasis P n q e₁ f) (l₁ l₂ ω : K) (s : ℕ) (hs : 1 ≤ s)
    (hsn : s < n) (hT : IsSuperalgebra (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity)
    (h1 : f * e₁ = l₁ • lpow e₁ (n - 1)) (h2 : f * lpow e₁ 2 = l₂ • lpow e₁ (n - 1))
    (h3 : f * f = ω • lpow e₁ s) :
    ∃ φ : (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).Alg ≃ₐ[K] A,
      (∀ i x, φ x ∈ P i ↔ x ∈ (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity i) ∧
        φ ((extTable K n cNFs (fun i => i) q l₁ l₂ ω s).vec 1) = e₁ ∧
        φ ((extTable K n cNFs (fun i => i) q l₁ l₂ ω s).vec n) = f := by
  obtain ⟨h0, -, -, hEf, hf3, -⟩ := h.core hn hP
  obtain ⟨b, hb⟩ := h.basis
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := ext_superIso hP.isSuperalgebra (by omega)
    (by rw [finrank_eq_card_basis b, Fintype.card_fin]) cNFs (fun i => i) q l₁ l₂ ω s hs hsn hT
    (lpow e₁) f h0 (by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hb]
      have hi := i.isLt
      split_ifs with hin
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_, ⟨by omega, by omega⟩, rfl⟩))
    (fun i j hi _ hj _ => lpow_mul_lpow_of_odd hP h.odd hi hj) (fun i _ _ => hEf i) h1 h2
    (fun k hk _ => hf3 k hk) h3 (fun i hi _ => h.lpow_mem hP hi) h.mem
  exact ⟨φ, hφ, hφ1 1 le_rfl (by omega), hφ2⟩

/-- Lemma (fs:lem:normal), the last statement, for `A^n_l`: `e_n = f` and the `e_k` satisfy the
multiplication table. -/
theorem normal_A_iso [CharZero K] (hn : 5 ≤ n) (hp : Even n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 0 e₁ f) : ∃ (l : K) (φ : (famA K n l).Alg ≃ₐ[K] A),
      (∀ i x, φ x ∈ P i ↔ x ∈ (famA K n l).parity i) ∧ φ ((famA K n l).vec 1) = e₁ ∧
        φ ((famA K n l).vec n) = f := by
  obtain ⟨l, h1, h2, h3⟩ := normal_A hn hp hP h
  exact ⟨l, h.exists_iso hn hP l 0 0 (n - 1) (by omega) (by omega)
    (famA_isZinbielSuperalgebra hn hp l).isSuperalgebra h1 (by rw [h2, zero_smul])
    (by rw [h3, zero_smul])⟩

theorem normal_B_iso [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 0 e₁ f) : ∃ (l ω : K) (φ : (famB K n l ω).Alg ≃ₐ[K] A),
      (∀ i x, φ x ∈ P i ↔ x ∈ (famB K n l ω).parity i) ∧ φ ((famB K n l ω).vec 1) = e₁ ∧
        φ ((famB K n l ω).vec n) = f := by
  obtain ⟨l, ω, h1, h2, h3⟩ := normal_B hn hp hP h
  exact ⟨l, ω, h.exists_iso hn hP 0 l ω (n - 1) (by omega) (by omega)
    (famB_isZinbielSuperalgebra hn hp l ω).isSuperalgebra (by rw [h1, zero_smul]) h2 h3⟩

theorem normal_C_iso [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 1 e₁ f) : ∃ (l ω : K) (φ : (famC K n l ω).Alg ≃ₐ[K] A),
      (∀ i x, φ x ∈ P i ↔ x ∈ (famC K n l ω).parity i) ∧ φ ((famC K n l ω).vec 1) = e₁ ∧
        φ ((famC K n l ω).vec n) = f := by
  obtain ⟨l, ω, h1, h2, h3⟩ := normal_C hn hp hP h
  exact ⟨l, ω, h.exists_iso hn hP l 0 ω (n - 1) (by omega) (by omega)
    (famC_isZinbielSuperalgebra hn hp l ω).isSuperalgebra h1 (by rw [h2, zero_smul]) h3⟩

theorem normal_D_iso [CharZero K] (hn : 5 ≤ n) (hp : Even n) (hP : IsZinbielSuperalgebra P)
    {e₁ f : A} (h : NormalBasis P n 1 e₁ f) : ∃ (l ω : K) (φ : (famD K n l ω).Alg ≃ₐ[K] A),
      (∀ i x, φ x ∈ P i ↔ x ∈ (famD K n l ω).parity i) ∧ φ ((famD K n l ω).vec 1) = e₁ ∧
        φ ((famD K n l ω).vec n) = f := by
  obtain ⟨l, ω, h1, h2, h3⟩ := normal_D hn hp hP h
  exact ⟨l, ω, h.exists_iso hn hP 0 l ω (n - 2) (by omega) (by omega)
    (famD_isZinbielSuperalgebra hn hp l ω).isSuperalgebra (by rw [h1, zero_smul]) h2 h3⟩

/-- A chain `ℓ_k(x)`, `x` odd, and a homogeneous `f` with `xf = 0` satisfy the hypotheses of
Lemma (fs:lem:normal). -/
theorem normalBasis_of_chain (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hn : 2 ≤ n)
    {q : ZMod 2} {x f : A} (hx1 : x ∈ P 1) (hf : f ∈ P q)
    (hx : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ∉ leftPow K A (k + 1))
    (hxf : ⊤ ≤ Submodule.span K {x, f} ⊔ leftPow K A 2) (h0 : x * f = 0) :
    NormalBasis P n q x f where
  odd := hx1
  mem := hf
  basis := exists_basis_of_chain hA hn hx hxf
  top := by
    rw [← lpow_succ x (by omega)]
    exact lpow_eq_zero_of_le hA hn x (by omega)
  mul_mem a b := by
    have : a * b ∈ leftPow K A 2 :=
      Filtration.mul_mem_of_eq hP le_rfl le_rfl rfl (Filtration.mem_one a) (Filtration.mem_one b)
    rw [leftPow_eq_span_chain hA hn hx le_rfl] at this
    exact Submodule.span_mono 
      (Set.image_mono (Set.Icc_subset_Icc_left (by omega : 1 ≤ 2))) this
  mul_last := h0

theorem SuperIsomorphic.symm {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    {Q : ZMod 2 → Submodule K B} (h : SuperIsomorphic P Q) : SuperIsomorphic Q P := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun i x => ?_⟩
  rw [← hφ i, AlgEquiv.apply_symm_apply]

theorem SuperIsomorphic.trans {B C : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [NonUnitalNonAssocRing C] [Module K C] {Q : ZMod 2 → Submodule K B}
    {R : ZMod 2 → Submodule K C} (h : SuperIsomorphic P Q) (h' : SuperIsomorphic Q R) :
    SuperIsomorphic P R := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun i x => (hψ i _).trans (hφ i x)⟩

/-- Proposition (fs:prop:lift), (A). -/
theorem lift_A [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (h : ∃ x : Gr hP, x ∈ Gr.part hP 1 ∧ x ∈ Gr.parity hP 1 ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ≠ 0) :
    (Even n ∧ ∃ l, SuperIsomorphic P (famA K n l).parity) ∨
      (Odd n ∧ ∃ l ω, SuperIsomorphic P (famB K n l ω).parity) ∨
      (Odd n ∧ ∃ l ω, SuperIsomorphic P (famC K n l ω).parity) ∨
      (Even n ∧ ∃ l ω, SuperIsomorphic P (famD K n l ω).parity) := by
  obtain ⟨x, hx1, hx⟩ := (hasChain_iff hP 1).2 h
  have hS := hP.isSuperalgebra
  have hx2 : x ∉ leftPow K A 2 := hx 1 le_rfl (by omega)
  obtain ⟨p, y, hy, hxy⟩ := Filtration.exists_complement hP hA (by omega) hx2
  -- `x y = x u₀`
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ ∈ Submodule.span K {x} ⊔ leftPow K A 2, x * u₀ = x * y := by
    have h1 : x * y ∈ leftPow K A 2 := Filtration.mul_mem_of_eq hP le_rfl le_rfl rfl
      (Filtration.mem_one x) (Filtration.mem_one y)
    have h2 : leftPow K A 2 ≤
        (Submodule.span K {x} ⊔ leftPow K A 2).map (LinearMap.mulLeft K x) := by
      rw [leftPow_eq_span_chain hA (by omega) hx le_rfl, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have := hk.1
      refine ⟨lpow x (k - 1), ?_, ?_⟩
      · rcases hk.1.eq_or_lt with rfl | hk2
        · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
        · rw [← leftPow_eq_span_chain hA (by omega) hx le_rfl]
          exact Submodule.mem_sup_right (leftPow_anti (by omega) (by omega : 2 ≤ k - 1)
            (lpow_mem_leftPow x (by omega)))
      · rw [LinearMap.mulLeft_apply, ← lpow_succ x (by omega), show k - 1 + 1 = k by omega]
    obtain ⟨u, hu, e⟩ := h2 h1
    exact ⟨u, hu, e⟩
  -- the homogeneous component of `u₀`
  set u := hS.component p u₀ with hu
  have hxu : x * u = x * y := by
    rw [hu, ← hS.component_mul_of_mem_left p hx1, hu₀.2]
    exact hS.component_of_mem (by rw [add_comm]; exact hS.mul_mem hx1 hy)
  have huV : u ∈ Submodule.span K {x} ⊔ leftPow K A 2 := by
    obtain ⟨a, ha, z, hz, hz'⟩ := Submodule.mem_sup.1 hu₀.1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [hu, ← hz', map_add, map_smul]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.mem_sup_right
      ((hS.isGradedSubspace_iff _).1 (isGradedSubspace_leftPow hP 2) z hz p))
    by_cases hp : 1 = p
    · subst hp
      rw [hS.component_of_mem hx1]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
    · rw [hS.component_of_mem_ne hx1 hp]
      exact Submodule.zero_mem _
  have hfP : y - u ∈ P p := sub_mem hy (hS.component_mem p u₀)
  have hspan : ⊤ ≤ Submodule.span K {x, y - u} ⊔ leftPow K A 2 := by
    have hxV : Submodule.span K {x} ⊔ leftPow K A 2 ≤
        Submodule.span K {x, y - u} ⊔ leftPow K A 2 :=
      sup_le_sup_right (Submodule.span_mono (by simp)) _
    refine hxy.trans (sup_le (Submodule.span_le.2 fun v hv => ?_) le_sup_right)
    rcases hv with hv | hv
    · rw [hv]
      exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · have h1 : y - u ∈ Submodule.span K {x, y - u} ⊔ leftPow K A 2 :=
        Submodule.mem_sup_left (Submodule.subset_span (by simp))
      have h2 := add_mem h1 (hxV huV)
      rw [sub_add_cancel] at h2
      rw [hv]
      exact h2
  have hN := normalBasis_of_chain hP hA (by omega) hx1 hfP hx hspan
    (by rw [mul_sub, hxu, sub_self])
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases Nat.even_or_odd n with hp | hp <;> rcases h01 p with rfl | rfl
  · obtain ⟨l, φ, hφ, -⟩ := normal_A_iso hn hp hP hN
    exact Or.inl ⟨hp, l, SuperIsomorphic.symm ⟨φ, hφ⟩⟩
  · obtain ⟨l, ω, φ, hφ, -⟩ := normal_D_iso hn hp hP hN
    exact Or.inr (Or.inr (Or.inr ⟨hp, l, ω, SuperIsomorphic.symm ⟨φ, hφ⟩⟩))
  · obtain ⟨l, ω, φ, hφ, -⟩ := normal_B_iso hn hp hP hN
    exact Or.inr (Or.inl ⟨hp, l, ω, SuperIsomorphic.symm ⟨φ, hφ⟩⟩)
  · obtain ⟨l, ω, φ, hφ, -⟩ := normal_C_iso hn hp hP hN
    exact Or.inr (Or.inr (Or.inl ⟨hp, l, ω, SuperIsomorphic.symm ⟨φ, hφ⟩⟩))

/-- Proposition (fs:prop:lift), (B). -/
theorem lift_B [CharZero K] (hn : 5 ≤ n) (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (hodd : P 1 ≠ ⊥)
    (h : ∃ y : Gr hP, y ∈ Gr.part hP 1 ∧ y ∈ Gr.parity hP 0 ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → lpow y k ≠ 0) :
    ∃ α, SuperIsomorphic P (famE K n α).parity := by
  have hB := (hasChain_iff (n := n) hP 0).2 h
  obtain ⟨y, hy0, hy⟩ := (hasChain_iff hP 0).2 h
  have hS := hP.isSuperalgebra
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hZ2 : leftPow K A 2 ≤ P 0 := fun w hw => by
    refine (isGradedSubspace_leftPow hP 2).induction (p := fun w => w ∈ P 0)
      (fun i v hv hvi => ?_) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) w hw
    rcases h01 i with rfl | rfl
    · exact hvi
    · rw [hB.eq_zero_of_odd hP hA hn hvi hv]
      exact Submodule.zero_mem _
  obtain ⟨p, x, hx, hxy⟩ := Filtration.exists_complement hP hA (by omega) (hy 1 le_rfl (by omega))
  obtain rfl : p = 1 := by
    rcases h01 p with rfl | rfl
    · exfalso
      have hall : ⊤ ≤ P 0 := hxy.trans (sup_le (Submodule.span_le.2 fun v hv => by
        rcases hv with hv | hv
        · rw [hv]; exact hy0
        · rw [hv]; exact hx) hZ2)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hodd
      exact absurd (hS.degree_unique hv0 hv (hall Submodule.mem_top)) (by decide)
    · rfl
  have hmul2 : ∀ a b : A, a * b ∈ leftPow K A 2 := fun a b =>
    Filtration.mul_mem_of_eq hP le_rfl le_rfl rfl (Filtration.mem_one a) (Filtration.mem_one b)
  have hpar : ∀ {m : ℕ}, 1 ≤ m → lpow y m ∈ P 0 := fun hm => by
    simpa using lpow_mem hS hy0 hm
  have hyx : ∀ k, 1 ≤ k → lpow y k * x = 0 := fun k hk =>
    hB.eq_zero_of_odd hP hA hn (by simpa using hS.mul_mem (hpar hk) hx) (hmul2 _ _)
  have hxy' : ∀ k, 1 ≤ k → x * lpow y k = 0 := fun k hk =>
    hB.eq_zero_of_odd hP hA hn (by simpa using hS.mul_mem hx (hpar hk)) (hmul2 _ _)
  have hE : ∀ i j, 1 ≤ i → 1 ≤ j → lpow y i * lpow y j = (cNF i j : K) • lpow y (i + j) :=
    fun i j hi hj => lpow_mul_lpow_of_even hP hy0 hi hj
  have h0 : ∀ k, n ≤ k → lpow y k = 0 := fun k hk => lpow_eq_zero_of_le hA (by omega) y hk
  obtain ⟨b, hb⟩ := exists_basis_of_chain hA (by omega) hy hxy
  obtain ⟨c, hc, hsum⟩ := exists_coords (E := lpow y) b hb h0
  -- `xx ∈ K e_N`
  have hw : x * x ∈ Submodule.span K (lpow y '' Set.Icc 1 (n - 1)) := by
    have := hmul2 x x
    rw [leftPow_eq_span_chain hA (by omega) hy le_rfl] at this
    exact Submodule.span_mono 
      (Set.image_mono (Set.Icc_subset_Icc_left (by omega : 1 ≤ 2))) this
  have hw1 : x * x * lpow y 1 = 0 := by
    have := hP.zinbiel hx hx (hpar (m := 1) le_rfl)
    rwa [hxy' 1 le_rfl, hyx 1 le_rfl, mul_zero, smul_zero, add_zero] at this
  have hcw : ∀ i, 1 ≤ i → i < n - 1 → c i (x * x) = 0 := by
    intro i hi hin
    have h2 := congrArg (c (i + 1)) hw1
    rw [hsum _ hw, Finset.sum_mul, map_sum, map_zero, Finset.sum_eq_single_of_mem i
      (Finset.mem_Icc.2 ⟨hi, by omega⟩), smul_mul_assoc, hE i 1 hi le_rfl, map_smul, map_smul,
      hc _ _ (by omega) (by omega) (by omega), ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
      mul_one] at h2
    · refine (mul_eq_zero.1 h2).resolve_right (Nat.cast_ne_zero.2 ?_)
      rw [cNF, show i + 1 - 1 = i by omega, Nat.choose_one_right]
      omega
    · intro j hj hji
      rw [Finset.mem_Icc] at hj
      rw [smul_mul_assoc, hE j 1 hj.1 le_rfl, map_smul, map_smul,
        hc _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), smul_zero, smul_zero]
  have hxx : x * x = c (n - 1) (x * x) • lpow y (n - 1) := by
    conv_lhs => rw [hsum _ hw]
    refine Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      fun i hi hin => ?_
    rw [Finset.mem_Icc] at hi
    rw [hcw i hi.1 (by omega), zero_smul]
  obtain ⟨φ, hφ, -⟩ := ext_superIso hS (by omega) hA.finrank_eq cNF (fun _ => 0) 1 0 0
    (c (n - 1) (x * x)) (n - 1) (by omega) (by omega)
    (famE_isZinbielSuperalgebra hn (c (n - 1) (x * x))).isSuperalgebra
    (lpow y) x h0 (by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hb]
      have hi := i.isLt
      split_ifs with hin
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_, ⟨by omega, by omega⟩, rfl⟩))
    (fun i j hi _ hj _ => hE i j hi hj) (fun i hi _ => hyx i hi)
    (by rw [hxy' 1 le_rfl, zero_smul]) (by rw [hxy' 2 (by omega), zero_smul])
    (fun k hk _ => hxy' k (by omega)) hxx (fun i hi _ => hpar hi) hx
  exact ⟨_, SuperIsomorphic.symm ⟨φ, hφ⟩⟩

end ZinbielGradings
