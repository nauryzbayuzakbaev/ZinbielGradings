import ZinbielGradings.SuperFil.Exist

/-!
# Computations modulo `Z^{k+1}` (Section 5.3)

The proofs of (fs:lem:chainodd), (fs:lem:chaineven) and (fs:prop:graded) for representatives:
an element of `G_k` is represented by `z ∈ Z^k`, and equalities hold modulo `Z^{k+1}`.
-/

open Module

namespace ZinbielGradings

namespace Filtration

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

theorem mul_mem_of_eq (hP : IsZinbielSuperalgebra P) {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hk : i + j = k) {x y : A} (hx : x ∈ leftPow K A i) (hy : y ∈ leftPow K A j) :
    x * y ∈ leftPow K A k := hk ▸ mul_mem_leftPow hP hi hj hx hy

theorem mem_one (x : A) : x ∈ leftPow K A 1 := Submodule.mem_top

theorem leftPow_eq_bot (hA : IsFiliform K A n) (hn : 2 ≤ n) {m : ℕ} (hm : n ≤ m) :
    leftPow K A m = ⊥ := by
  have := hA.finite
  rw [← Submodule.finrank_eq_zero]
  have h1 := Submodule.finrank_mono (leftPow_anti (K := K) (A := A) (by omega : 1 ≤ n) hm)
  have h2 := hA.finrank_leftPow n hn le_rfl
  omega

/-- `Z^{k+1} ≠ Z^k` for `1 ≤ k ≤ n - 1`. -/
theorem not_le (hA : IsFiliform K A n) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ¬ leftPow K A k ≤ leftPow K A (k + 1) := by
  intro h
  have := hA.finite
  have h1 := Submodule.finrank_mono h
  have h2 := hA.finrank_leftPow (k + 1) (by omega) (by omega)
  rcases hk.eq_or_lt with rfl | hk
  · have : finrank K (leftPow K A 1) = n := (finrank_top K A).trans hA.finrank_eq
    omega
  · have := hA.finrank_leftPow k (by omega) (by omega)
    omega

/-- `Z^k = K z + Z^{k+1}` if `z ∈ Z^k ∖ Z^{k+1}`, `2 ≤ k ≤ n - 1`. -/
theorem exists_smul_sub_mem (hA : IsFiliform K A n) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) {z : A}
    (hz : z ∈ leftPow K A k) (hz' : z ∉ leftPow K A (k + 1)) {w : A} (hw : w ∈ leftPow K A k) :
    ∃ c : K, w - c • z ∈ leftPow K A (k + 1) := by
  have := hA.finite
  have hle : Submodule.span K {z} ⊔ leftPow K A (k + 1) ≤ leftPow K A k :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hz) (leftPow_succ_le (by omega))
  have hlt : leftPow K A (k + 1) < Submodule.span K {z} ⊔ leftPow K A (k + 1) :=
    lt_of_le_of_ne le_sup_right fun h => hz' (by
      rw [h]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self z))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := hA.finrank_leftPow (k + 1) (by omega) (by omega)
  have h3 := hA.finrank_leftPow k (by omega) (by omega)
  have h4 := Submodule.finrank_mono hle
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← heq] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  exact ⟨c, by simpa using hb⟩

/-- Homogeneous elements of `Z^k ∖ Z^{k+1}` have the same parity. -/
theorem parity_unique (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n - 1) {i j : ZMod 2} {z w : A} (hzi : z ∈ P i) (hwj : w ∈ P j)
    (hz : z ∈ leftPow K A k) (hz' : z ∉ leftPow K A (k + 1)) (hw : w ∈ leftPow K A k)
    (hw' : w ∉ leftPow K A (k + 1)) : i = j := by
  by_contra hij
  obtain ⟨c, hc⟩ := exists_smul_sub_mem hA hk hkn hz hz' hw
  have hS := hP.isSuperalgebra
  have := (hS.isGradedSubspace_iff _).1 (isGradedSubspace_leftPow hP (k + 1)) _ hc j
  rw [map_sub, map_smul, hS.component_of_mem hwj, hS.component_of_mem_ne hzi hij, smul_zero,
    sub_zero] at this
  exact hw' this

/-- If `Z = K x + K y + Z²` and `Z^k = K z + Z^{k+1}`, then `Z^{k+1}` is spanned by `xz`, `yz`
modulo `Z^{k+2}`. -/
theorem mul_not_mem (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) {x y z : A}
    (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2) {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n - 1)
    (hz : z ∈ leftPow K A k) (hz' : z ∉ leftPow K A (k + 1)) (hyz : y * z ∈ leftPow K A (k + 2)) :
    x * z ∉ leftPow K A (k + 2) := by
  intro hxz
  refine not_le hA (by omega) (by omega : 1 ≤ k + 1) hkn ?_
  rw [leftPow_succ (by omega : 1 ≤ k), Submodule.map₂_le]
  intro a _ w hw
  obtain ⟨c, hc⟩ := exists_smul_sub_mem hA hk (by omega) hz hz' hw
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 (hxy (Submodule.mem_top (x := a)))
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 ha₁
  have e : (s • x + t • y + a₂) * w = c • (s • (x * z) + t • (y * z)) + c • (a₂ * z) +
      (s • x + t • y + a₂) * (w - c • z) := by
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [LinearMap.mul_apply', e]
  refine add_mem (add_mem (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hxz)
    (Submodule.smul_mem _ _ hyz))) (Submodule.smul_mem _ _ ?_)) ?_
  · exact mul_mem_of_eq hP (by omega) (by omega) (by omega : 2 + k = k + 2) ha₂ hz
  · exact mul_mem_of_eq hP le_rfl (by omega) (by omega : 1 + (k + 1) = k + 2) (mem_one _) hc

theorem koszulSign_zero_left (i : ZMod 2) : koszulSign 0 i = 1 :=
  ite_eq_right fun h => absurd h.1 (by decide)

theorem koszulSign_zero_right (i : ZMod 2) : koszulSign i 0 = 1 :=
  ite_eq_right fun h => absurd h.2 (by decide)

/-- Lemma (fs:lem:chainodd) for representatives. -/
theorem chain_odd [CharZero K] (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    {x y : A} (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2) (hx : x ∈ P 1) {p : ZMod 2}
    (hy : y ∈ P p) (hxx : x * x ∉ leftPow K A 3) (hyx : y * x ∈ leftPow K A 3)
    (hyxx : y * (x * x) ∈ leftPow K A 4) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    lpow x k ∉ leftPow K A (k + 1) := by
  have hS := hP.isSuperalgebra
  rcases hk.eq_or_lt with rfl | hk
  · exact fun h => hxx (mul_mem_of_eq hP le_rfl (by omega) (by omega : 1 + 2 = 3) (mem_one x) h)
  have hf : ∀ {m}, 1 ≤ m → lpow x m ∈ leftPow K A m := fun h => lpow_mem_leftPow x h
  have hpar : ∀ {m : ℕ}, 1 ≤ m → lpow x m ∈ P (m : ZMod 2) := fun h => by
    simpa using lpow_mem hS hx h
  -- `y f_k = 0` in `G_{k+1}`
  have hyf : ∀ m, 2 ≤ m → y * lpow x m ∈ leftPow K A (m + 2) := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
    · by_cases hl : l = 1
      · subst hl; exact hyxx
      · have h := hP.zinbiel hy (hpar (m := 2) (by omega)) (hpar (m := 2 * l - 2) (by omega))
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, koszulSign_zero_left, one_smul,
          lpow_mul_lpow_of_odd (K := K) hP hx (by omega) (by omega),
          lpow_mul_lpow_of_odd (K := K) hP hx (by omega) (by omega),
          show 2 * l - 2 + 2 = 2 * l by omega, show 2 + (2 * l - 2) = 2 * l by omega,
          mul_smul_comm, mul_smul_comm, ← add_smul, ← Nat.cast_add, cNFs_two (by omega)] at h
        have hc : (((2 * l - 2) / 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [← inv_smul_smul₀ hc (y * lpow x (2 * l)), ← h]
        exact Submodule.smul_mem _ _ (mul_mem_of_eq hP (by omega) (by omega)
          (by omega : 4 + (2 * l - 2) = 2 * l + 2) hyxx (hf (by omega)))
    · have h := hP.zinbiel hy hx (hpar (m := 2 * l) (by omega))
      rw [lpow_mul_one hP hx (by omega), ite_eq_right (by omega), mul_zero, smul_zero, add_zero,
        ← lpow_succ x (by omega)] at h
      rw [← h]
      exact mul_mem_of_eq hP (by omega) (by omega) (by omega : 3 + 2 * l = 2 * l + 1 + 2) hyx
        (hf (by omega))
  induction k, hk using Nat.le_induction with
  | base => exact hxx
  | succ m hm ih =>
    rw [lpow_succ x (by omega)]
    exact mul_not_mem hP hA hxy hm hkn (hf (by omega)) (ih (by omega) (by omega)) (hyf m hm)

/-- Lemma (fs:lem:chaineven) for representatives. -/
theorem chain_even [CharZero K] (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    {x y : A} (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2) {p : ZMod 2}
    (hx : x ∈ P p) (hy : y ∈ P 0) (hyy : y * y ∉ leftPow K A 3) (hxy0 : x * y ∈ leftPow K A 3)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : lpow y k ∉ leftPow K A (k + 1) := by
  have hS := hP.isSuperalgebra
  rcases hk.eq_or_lt with rfl | hk
  · exact fun h => hyy (mul_mem_of_eq hP le_rfl (by omega) (by omega : 1 + 2 = 3) (mem_one y) h)
  have hf : ∀ {m}, 1 ≤ m → lpow y m ∈ leftPow K A m := fun h => lpow_mem_leftPow y h
  have hpar : ∀ {m : ℕ}, 1 ≤ m → lpow y m ∈ P 0 := fun h => by
    simpa using lpow_mem hS hy h
  have hxf : ∀ m, 2 ≤ m → x * lpow y m ∈ leftPow K A (m + 2) := by
    intro m hm
    have h := hP.zinbiel hx hy (hpar (m := m - 1) (by omega))
    have h1 : lpow y (m - 1) * y = ((m - 1 : ℕ) : K) • lpow y m := by
      have := lpow_mul_lpow_of_even (K := K) hP hy (i := m - 1) (j := 1) (by omega) le_rfl
      rw [show m - 1 + 1 - 1 = m - 1 by omega, Nat.choose_one_right,
        show m - 1 + 1 = m by omega] at this
      exact this
    have h2 : y * lpow y (m - 1) = lpow y m := by
      rw [← lpow_succ y (by omega), show m - 1 + 1 = m by omega]
    rw [koszulSign_zero_left, one_smul, h1, h2, mul_smul_comm] at h
    have e : (x * lpow y m + ((m - 1 : ℕ) : K) • (x * lpow y m)) =
        (m : K) • (x * lpow y m) := by
      nth_rewrite 1 [← one_smul K (x * lpow y m)]
      rw [← add_smul, ← Nat.cast_one, ← Nat.cast_add, show 1 + (m - 1) = m by omega]
    rw [e] at h
    have hc : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← inv_smul_smul₀ hc (x * lpow y m), ← h]
    exact Submodule.smul_mem _ _ (mul_mem_of_eq hP (by omega) (by omega)
      (by omega : 3 + (m - 1) = m + 2) hxy0 (hf (by omega)))
  induction k, hk using Nat.le_induction with
  | base => exact hyy
  | succ m hm ih =>
    rw [lpow_succ y (by omega)]
    exact mul_not_mem hP hA (by rwa [Set.pair_comm]) hm hkn (hf (by omega))
      (ih (by omega) (by omega))
      (hxf m hm)

/-- A homogeneous element `ε_k ∈ Z^k ∖ Z^{k+1}` and the coefficient `χ` with respect to it. -/
theorem exists_coefficient (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) : ∃ (s : ZMod 2) (ε : A) (χ : A →ₗ[K] K), ε ∈ P s ∧
      ε ∈ leftPow K A k ∧ (∀ w ∈ leftPow K A (k + 1), χ w = 0) ∧
      (∀ w ∈ leftPow K A k, w - χ w • ε ∈ leftPow K A (k + 1)) ∧
      ∀ i, i ≠ s → ∀ w ∈ leftPow K A k, w ∈ P i → χ w = 0 := by
  obtain ⟨s, ε, hεs, hε, hε'⟩ : ∃ s ε, ε ∈ P s ∧ ε ∈ leftPow K A k ∧
      ε ∉ leftPow K A (k + 1) := by
    by_contra! hcon
    refine not_le hA (by omega) (by omega : 1 ≤ k) hkn fun x hx => ?_
    exact (isGradedSubspace_leftPow hP k).induction (fun i y hy hyi => hcon i y hyi hy)
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) x hx
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_le_ker_of_notMem hε'
  have h0 : ∀ w ∈ leftPow K A (k + 1), ((f ε)⁻¹ • f) w = 0 := fun w hw => by
    rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hfker hw), smul_zero]
  have h1 : ∀ w ∈ leftPow K A k, w - ((f ε)⁻¹ • f) w • ε ∈ leftPow K A (k + 1) := by
    intro w hw
    obtain ⟨c, hc⟩ := exists_smul_sub_mem hA hk hkn hε hε' hw
    have := h0 _ hc
    rw [map_sub, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, inv_mul_cancel₀ hf, mul_one, sub_eq_zero] at this
    rw [LinearMap.smul_apply, smul_eq_mul, this]
    exact hc
  refine ⟨s, ε, (f ε)⁻¹ • f, hεs, hε, h0, h1, fun i hi w hw hwi => ?_⟩
  by_contra hne
  refine hi (parity_unique hP hA hk hkn hwi hεs hw (fun h => hne (h0 w h)) hε hε')

theorem coefficient_mul (hP : IsZinbielSuperalgebra P) {k j m : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hm : k + 1 + j = m) {χ χ' : A →ₗ[K] K} {ε : A}
    (h1 : ∀ w ∈ leftPow K A k, w - χ w • ε ∈ leftPow K A (k + 1))
    (h0 : ∀ w ∈ leftPow K A m, χ' w = 0) {a w : A} (ha : a ∈ leftPow K A j)
    (hw : w ∈ leftPow K A k) :
    χ' (a * w) = χ w * χ' (a * ε) ∧ χ' (w * a) = χ w * χ' (ε * a) := by
  constructor
  · have := h0 _ (mul_mem_of_eq hP hj (by omega) (by omega : j + (k + 1) = m) ha (h1 w hw))
    rwa [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, sub_eq_zero] at this
  · have := h0 _ (mul_mem_of_eq hP (by omega) hj hm (h1 w hw) ha)
    rwa [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul, sub_eq_zero] at this

/-- The numbers `β`, `λ_2`, `μ_2`, `λ_3`, `μ_3`, `γ` of the proof of (fs:prop:graded) and the
equations (fs:eq:G1)–(fs:eq:G3) for them; `s` and `t` are the parities of `ε_2` and `ε_3`. -/
theorem exists_system (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hn : 5 ≤ n) :
    ∃ (s t : ZMod 2) (β : A →ₗ[K] A →ₗ[K] K) (l₂ m₂ l₃ m₃ : A →ₗ[K] K) (γ : K),
      (∀ a b, β a b = 0 ↔ a * b ∈ leftPow K A 3) ∧
      (∀ a b c, β b c * l₂ a = 0 → a * (b * c) ∈ leftPow K A 4) ∧
      (∀ w ∈ leftPow K A 2, l₂ w = 0 ∧ l₃ w = 0 ∧ ∀ a, β a w = 0 ∧ β w a = 0) ∧
      (∃ a b, β a b ≠ 0) ∧ (∃ a, l₂ a ≠ 0) ∧ (∃ a, l₃ a ≠ 0) ∧
      (∀ a i j b c, a ∈ P i → b ∈ P j → ∀ k, c ∈ P k →
        β a b * m₂ c = l₂ a * (β b c + (koszulSign j k : K) * β c b)) ∧
      (∀ a i j b, a ∈ P i → b ∈ P j →
        l₂ a * m₃ b = l₃ a * (m₂ b + (koszulSign s j : K) * l₂ b)) ∧
      (∀ a i j b, a ∈ P i → b ∈ P j →
        γ * β a b = l₃ a * (l₂ b + (koszulSign j s : K) * m₂ b)) ∧
      (∀ i j a b, a ∈ P i → b ∈ P j → i + j ≠ s → β a b = 0) ∧
      ∀ i a, a ∈ P i → i + s ≠ t → l₂ a = 0 ∧ m₂ a = 0 := by
  obtain ⟨s, ε₂, χ₂, hε₂s, hε₂, h₂0, h₂1, h₂p⟩ :=
    exists_coefficient hP hA (k := 2) le_rfl (by omega)
  obtain ⟨t, ε₃, χ₃, hε₃s, hε₃, h₃0, h₃1, h₃p⟩ :=
    exists_coefficient hP hA (k := 3) (by omega) (by omega)
  obtain ⟨u, ε₄, χ₄, -, -, h₄0, h₄1, -⟩ :=
    exists_coefficient hP hA (k := 4) (by omega) (by omega)
  have hS := hP.isSuperalgebra
  have m11 : ∀ a b : A, a * b ∈ leftPow K A 2 := fun a b =>
    mul_mem_of_eq hP le_rfl le_rfl rfl (mem_one a) (mem_one b)
  have m12 : ∀ (a : A) {w}, w ∈ leftPow K A 2 → a * w ∈ leftPow K A 3 := fun a w hw =>
    mul_mem_of_eq hP le_rfl (by omega) rfl (mem_one a) hw
  have m21 : ∀ (a : A) {w}, w ∈ leftPow K A 2 → w * a ∈ leftPow K A 3 := fun a w hw =>
    mul_mem_of_eq hP (by omega) le_rfl rfl hw (mem_one a)
  have m13 : ∀ (a : A) {w}, w ∈ leftPow K A 3 → a * w ∈ leftPow K A 4 := fun a w hw =>
    mul_mem_of_eq hP le_rfl (by omega) rfl (mem_one a) hw
  have m22 : ∀ {v w : A}, v ∈ leftPow K A 2 → w ∈ leftPow K A 2 → v * w ∈ leftPow K A 4 :=
    fun hv hw => mul_mem_of_eq hP (by omega) (by omega) rfl hv hw
  -- products with elements of `Z²` and `Z³`
  have c23 : ∀ (a : A) {w}, w ∈ leftPow K A 2 →
      χ₃ (a * w) = χ₂ w * χ₃ (a * ε₂) ∧ χ₃ (w * a) = χ₂ w * χ₃ (ε₂ * a) := fun a w hw =>
    coefficient_mul hP (by omega) le_rfl rfl h₂1 h₃0 (mem_one a) hw
  have c34 : ∀ (a : A) {w}, w ∈ leftPow K A 3 →
      χ₄ (a * w) = χ₃ w * χ₄ (a * ε₃) ∧ χ₄ (w * a) = χ₃ w * χ₄ (ε₃ * a) := fun a w hw =>
    coefficient_mul hP (by omega) le_rfl rfl h₃1 h₄0 (mem_one a) hw
  have c24 : ∀ {w}, w ∈ leftPow K A 2 → χ₄ (w * ε₂) = χ₂ w * χ₄ (ε₂ * ε₂) := fun hw =>
    (coefficient_mul hP (by omega) (by omega) (by omega : 2 + 1 + 2 = 5) h₂1 h₄0 hε₂ hw).2
  have of0 : ∀ {k : ℕ} {χ : A →ₗ[K] K} {ε : A}, (∀ w ∈ leftPow K A k, w - χ w • ε ∈
      leftPow K A (k + 1)) → ∀ {w}, w ∈ leftPow K A k → χ w = 0 → w ∈ leftPow K A (k + 1) :=
    fun h w hw h0 => by simpa [h0] using h w hw
  have nonzero : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n - 1 → ∃ a : A, ∃ w ∈ leftPow K A k,
      a * w ∉ leftPow K A (k + 2) := by
    intro k hk hkn
    by_contra! hcon
    refine not_le hA (by omega) (by omega : 1 ≤ k + 1) hkn ?_
    rw [leftPow_succ hk, Submodule.map₂_le]
    exact fun a _ w hw => hcon a w hw
  refine ⟨s, t, (LinearMap.mul K A).compr₂ χ₂, χ₃.comp (LinearMap.mulRight K ε₂),
    χ₃.comp (LinearMap.mulLeft K ε₂), χ₄.comp (LinearMap.mulRight K ε₃),
    χ₄.comp (LinearMap.mulLeft K ε₃), χ₄ (ε₂ * ε₂), ?_⟩
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b => ⟨fun h => of0 h₂1 (m11 a b) h, fun h => h₂0 _ h⟩
  · exact fun a b c h => of0 h₃1 (m12 a (m11 b c)) (by rw [(c23 a (m11 b c)).1, h])
  · intro w hw
    exact ⟨h₃0 _ (m22 hw hε₂), h₄0 _ (mul_mem_of_eq hP (by omega) (by omega)
      (by omega : 2 + 3 = 4 + 1) hw hε₃),
      fun a => ⟨h₂0 _ (m12 a hw), h₂0 _ (m21 a hw)⟩⟩
  · obtain ⟨a, w, -, h⟩ := nonzero (k := 1) le_rfl (by omega)
    exact ⟨a, w, fun h0 => h (of0 h₂1 (m11 a w) h0)⟩
  · obtain ⟨a, w, hw, h⟩ := nonzero (k := 2) (by omega) (by omega)
    exact ⟨a, fun h0 => h (of0 h₃1 (m12 a hw) (by rw [(c23 a hw).1, h0, mul_zero]))⟩
  · obtain ⟨a, w, hw, h⟩ := nonzero (k := 3) (by omega) (by omega)
    exact ⟨a, fun h0 => h (of0 h₄1 (m13 a hw) (by rw [(c34 a hw).1, h0, mul_zero]))⟩
  · intro a i j b c ha hb k hc
    have h := congrArg χ₃ (hP.zinbiel ha hb hc)
    rw [map_add, map_zsmul, (c23 c (m11 a b)).2, (c23 a (m11 b c)).1, (c23 a (m11 c b)).1,
      zsmul_eq_mul] at h
    rw [h]; ring
  · intro a i j b ha hb
    have h := congrArg χ₄ (hP.zinbiel ha hε₂s hb)
    rw [map_add, map_zsmul, (c34 b (m12 a hε₂)).2, (c34 a (m21 b hε₂)).1, (c34 a (m12 b hε₂)).1,
      zsmul_eq_mul] at h
    rw [h]; ring
  · intro a i j b ha hb
    have h := congrArg χ₄ (hP.zinbiel ha hb hε₂s)
    rw [map_add, map_zsmul, c24 (m11 a b), (c34 a (m21 b hε₂)).1, (c34 a (m12 b hε₂)).1,
      zsmul_eq_mul] at h
    rw [mul_comm, h]; ring
  · exact fun i j a b ha hb h => h₂p _ h _ (m11 a b) (hS.mul_mem ha hb)
  · exact fun i a ha h => ⟨h₃p _ h _ (m12 a hε₂) (hS.mul_mem ha hε₂s),
      h₃p _ (by rwa [add_comm]) _ (m21 a hε₂) (hS.mul_mem hε₂s ha)⟩

/-- `G_1` is not even if `Z_1 ≠ 0`. -/
theorem exists_odd_not_mem (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hn : 2 ≤ n)
    (hodd : P 1 ≠ ⊥) : ∃ x ∈ P 1, x ∉ leftPow K A 2 := by
  by_contra! hcon
  have hS := hP.isSuperalgebra
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have h1 : (⊤ : Submodule K A) ≤ P 0 ⊔ leftPow K A 2 := by
    rw [← hS.iSup_eq_top]
    refine iSup_le fun i => ?_
    rcases h01 i with rfl | rfl
    · exact le_sup_left
    · exact fun x hx => Submodule.mem_sup_right (hcon x hx)
  have h2 : ∀ k, 1 ≤ k → leftPow K A k ≤ P 0 ⊔ leftPow K A (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h1
    | succ k hk ih =>
      rw [leftPow_succ hk, Submodule.map₂_le]
      intro a _ w hw
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 (h1 (Submodule.mem_top (x := a)))
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 (ih hw)
      have hw₁' : w₁ ∈ leftPow K A k := by
        simpa using sub_mem hw (leftPow_succ_le hk hw₂)
      have e : (a₁ + a₂) * (w₁ + w₂) = a₁ * w₁ + (a₂ * w₁ + (a₁ + a₂) * w₂) := by
        simp only [add_mul, mul_add]; abel
      rw [LinearMap.mul_apply', e]
      refine Submodule.add_mem_sup ?_ (add_mem ?_ ?_)
      · simpa using hS.mul_mem ha₁ hw₁
      · exact mul_mem_of_eq hP (by omega) hk (by omega : 2 + k = k + 1 + 1) ha₂ hw₁'
      · exact mul_mem_of_eq hP le_rfl (by omega) (by omega : 1 + (k + 1) = k + 1 + 1)
          (mem_one _) hw₂
  have h3 : ∀ k, 1 ≤ k → (⊤ : Submodule K A) ≤ P 0 ⊔ leftPow K A k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_sup_right
    | succ k hk ih => exact ih.trans (sup_le le_sup_left (h2 k hk))
  have h4 := h3 n (by omega)
  rw [leftPow_eq_bot hA hn le_rfl, sup_bot_eq] at h4
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hodd
  exact absurd (hS.degree_unique hv0 hv (h4 Submodule.mem_top)) (by decide)

/-- A homogeneous `x ∉ Z²` is completed by a homogeneous `y` to a basis of `Z` modulo `Z²`. -/
theorem exists_complement (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hn : 2 ≤ n)
    {x : A} (hx : x ∉ leftPow K A 2) : ∃ (p : ZMod 2) (y : A), y ∈ P p ∧
      ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2 := by
  have := hA.finite
  have h2 := hA.finrank_leftPow 2 le_rfl hn
  have hA' := hA.finrank_eq
  set V := Submodule.span K {x} ⊔ leftPow K A 2 with hV
  have hVle : finrank K V ≤ 1 + (n - 2) := by
    have := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K {x}) (leftPow K A 2)
    have h1 := finrank_span_singleton (K := K) (v := x) (fun h => hx (by rw [h]; exact zero_mem _))
    rw [h1, h2] at this
    exact this
  obtain ⟨p, y, hy, hyV⟩ : ∃ p y, y ∈ P p ∧ y ∉ V := by
    by_contra! hcon
    have : (⊤ : Submodule K A) ≤ V := by
      rw [← hP.isSuperalgebra.iSup_eq_top, iSup_le_iff]
      exact fun i x hx => hcon i x hx
    have := Submodule.finrank_mono this
    rw [finrank_top] at this
    omega
  refine ⟨p, y, hy, (Submodule.eq_top_of_finrank_eq ?_).ge⟩
  have l1 : leftPow K A 2 < V := lt_of_le_of_ne le_sup_right fun h => hx (by
    rw [h]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
  have l2 : V < Submodule.span K {x, y} ⊔ leftPow K A 2 :=
    lt_of_le_of_ne (sup_le_sup_right (Submodule.span_mono (by simp)) _) fun h => hyV (by
      rw [h]; exact Submodule.mem_sup_left (Submodule.subset_span (by simp)))
  have e1 := Submodule.finrank_lt_finrank_of_lt l1
  have e2 := Submodule.finrank_lt_finrank_of_lt l2
  have e3 := Submodule.finrank_le (Submodule.span K {x, y} ⊔ leftPow K A 2)
  omega

/-- A linear form vanishing on `Z²` and on `x`, `y` is zero. -/
theorem ne_zero_on_pair {x y : A} (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2)
    {f : A →ₗ[K] K} (hf : ∀ w ∈ leftPow K A 2, f w = 0) {a : A} (ha : f a ≠ 0) :
    f x ≠ 0 ∨ f y ≠ 0 := by
  by_contra! h
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 (hxy (Submodule.mem_top (x := a)))
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 ha₁
  exact ha (by simp [h.1, h.2, hf _ ha₂])

end Filtration

open Filtration

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

/-- There is a homogeneous `x ∈ Z` of parity `p` with `ℓ_k(x) ∉ Z^{k+1}` for `1 ≤ k ≤ n - 1`.
By `hasChain_iff` this means: there is `x ∈ G_1` of parity `p` with `x^{(k)} ≠ 0` in `gr Z`. -/
def HasChain (P : ZMod 2 → Submodule K A) (n : ℕ) (p : ZMod 2) : Prop :=
  ∃ x ∈ P p, ∀ k, 1 ≤ k → k ≤ n - 1 → lpow x k ∉ leftPow K A (k + 1)

/-- Proposition (fs:prop:graded), Case 1 of the proof, in coordinates. -/
theorem hasChain_of_odd_odd [CharZero K] (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (hn : 5 ≤ n) {x y : A} (hx : x ∈ P 1) (hy : y ∈ P 1)
    (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2) : HasChain P n 1 := by
  obtain ⟨s, t, β, l₂, m₂, l₃, m₃, γ, hβ0, hβ1, hZ, ⟨a₁, b₁, hab⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩,
    G1, G2, G3, hp1, -⟩ := exists_system hP hA hn
  have hodd : ∀ {f : A →ₗ[K] K}, (∀ w ∈ leftPow K A 2, f w = 0) → ∀ {a}, f a ≠ 0 →
      ∃ v ∈ P 1, f v ≠ 0 := fun hf a ha => by
    rcases ne_zero_on_pair hxy hf ha with h | h
    exacts [⟨x, hx, h⟩, ⟨y, hy, h⟩]
  obtain ⟨b, hb, hab⟩ := hodd (f := β a₁) (fun w hw => ((hZ w hw).2.2 a₁).1) hab
  obtain ⟨a, ha, hab⟩ := hodd (f := β.flip b) (fun w hw => ((hZ w hw).2.2 b).2) hab
  rw [LinearMap.flip_apply] at hab
  obtain ⟨v, hv, hl₃⟩ := hodd (fun w hw => (hZ w hw).2.1) ha₃
  have hs : s = 0 := by
    by_contra h
    exact hab (hp1 1 1 a b ha hb (fun h' => h (by rw [← h']; decide)))
  subst hs
  have sgn : ((koszulSign 1 1 : ℤ) : K) = -1 := by
    rw [show koszulSign 1 1 = -1 by decide]; simp
  -- it is enough to find a suitable pair
  suffices key : ∀ {x y : A}, x ∈ P 1 → y ∈ P 1 →
      ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2 → l₂ x ≠ 0 → HasChain P n 1 by
    rcases ne_zero_on_pair hxy (fun w hw => (hZ w hw).1) ha₂ with h | h
    · exact key hx hy hxy h
    · exact key hy hx (by rwa [Set.pair_comm]) h
  intro x y hx hy hxy hlx
  have g1 : ∀ {a b c}, a ∈ P 1 → b ∈ P 1 → c ∈ P 1 →
      β a b * m₂ c = l₂ a * (β b c - β c b) := fun ha hb hc => by
    rw [G1 _ _ _ _ _ ha hb _ hc, sgn]; ring
  -- `μ_2 = 0`
  have hm : ∀ c ∈ P 1, m₂ c = 0 := by
    intro c₀ hc₀
    by_contra hm
    have ht : ∀ {a b}, a ∈ P 1 → b ∈ P 1 → β a b * m₂ c₀ = l₂ a * (β b c₀ - β c₀ b) :=
      fun ha hb => g1 ha hb hc₀
    have hτ : ∀ {b c}, b ∈ P 1 → c ∈ P 1 → (β b c₀ - β c₀ b) * (m₂ c + l₂ c) =
        l₂ b * (β c c₀ - β c₀ c) := by
      intro b c hb hc
      apply mul_left_cancel₀ hlx
      have e1 := g1 hx hb hc
      have e2 := ht hx hb
      have e3 := ht hb hc
      have e4 := ht hc hb
      linear_combination m₂ c₀ * e1 - m₂ c * e2 + l₂ x * e3 - l₂ x * e4
    have hτb : β b c₀ - β c₀ b ≠ 0 := fun h => by
      have := ht ha hb
      rw [h, mul_zero] at this
      exact (mul_ne_zero hab hm) this
    have e1 := hτ hb hc₀
    rw [sub_self, mul_zero] at e1
    have e2 : m₂ c₀ + l₂ c₀ = 0 := (mul_eq_zero.1 e1).resolve_left hτb
    have e3 := hτ hc₀ hb
    rw [sub_self, zero_mul] at e3
    have e4 := (mul_eq_zero.1 e3.symm).resolve_right hτb
    exact hm (by rw [e4, add_zero] at e2; exact e2)
  -- `β` is symmetric
  have hsym : ∀ {b c}, b ∈ P 1 → c ∈ P 1 → β b c = β c b := by
    intro b c hb hc
    have := g1 hx hb hc
    rw [hm c hc, mul_zero] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hlx)
  have g2 : ∀ {a b}, a ∈ P 1 → b ∈ P 1 → l₂ a * m₃ b = l₃ a * l₂ b := fun ha hb => by
    rw [G2 _ _ _ _ ha hb, hm _ hb, koszulSign_zero_left]; simp
  have g3 : ∀ {a b}, a ∈ P 1 → b ∈ P 1 → γ * β a b = l₃ a * l₂ b := fun ha hb => by
    rw [G3 _ _ _ _ ha hb, hm _ hb]; simp
  have hl₃x : l₃ x ≠ 0 := by
    intro h0
    have e1 := g2 hx hx
    rw [h0, zero_mul] at e1
    have e2 := g2 hv hx
    rw [(mul_eq_zero.1 e1).resolve_left hlx, mul_zero] at e2
    exact (mul_ne_zero hl₃ hlx) e2.symm
  have hβx : β x x ≠ 0 := fun h => by
    have := g3 hx hx
    rw [h, mul_zero] at this
    exact (mul_ne_zero hl₃x hlx) this.symm
  set y' := y - (β x y / β x x) • x with hy'
  have hy'P : y' ∈ P 1 := sub_mem hy (Submodule.smul_mem _ _ hx)
  have h1 : β x y' = 0 := by
    rw [hy', map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hβx, sub_self]
  have h2 : l₂ y' = 0 := by
    have := g3 hx hy'P
    rw [h1, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hl₃x
  have hxy' : ⊤ ≤ Submodule.span K {x, y'} ⊔ leftPow K A 2 := by
    refine hxy.trans (sup_le_sup_right (Submodule.span_le.2 ?_) _)
    have hyV : y ∈ Submodule.span K {x, y'} :=
      Submodule.mem_span_pair.2 ⟨β x y / β x x, 1, by rw [one_smul]; exact add_sub_cancel _ _⟩
    intro v hv
    rcases hv with hv | hv
    · rw [hv]; exact Submodule.subset_span (by simp)
    · rw [hv]; exact hyV
  refine ⟨x, hx, fun k hk hkn => Filtration.chain_odd hP hA hxy' hx hy'P
    (fun h => hβx ((hβ0 _ _).2 h)) ((hβ0 _ _).1 (by rw [← hsym hx hy'P, h1]))
    (hβ1 _ _ _ (by rw [h2, mul_zero])) hk hkn⟩

/-- Proposition (fs:prop:graded), Case 2 of the proof. -/
theorem hasChain_of_odd_even [CharZero K] (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (hn : 5 ≤ n) {x y : A} (hx : x ∈ P 1) (hy : y ∈ P 0)
    (hxy : ⊤ ≤ Submodule.span K {x, y} ⊔ leftPow K A 2) : HasChain P n 1 ∨ HasChain P n 0 := by
  obtain ⟨s, t, β, l₂, m₂, l₃, m₃, γ, hβ0, hβ1, hZ, ⟨a₁, b₁, hab⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩,
    G1, G2, G3, hp1, hp2⟩ := exists_system hP hA hn
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hl₂ := ne_zero_on_pair hxy (fun w hw => (hZ w hw).1) ha₂
  have hl₃ := ne_zero_on_pair hxy (fun w hw => (hZ w hw).2.1) ha₃
  have hβ : β x x ≠ 0 ∨ β x y ≠ 0 ∨ β y x ≠ 0 ∨ β y y ≠ 0 := by
    have h1 := ne_zero_on_pair hxy (f := β a₁) (fun w hw => ((hZ w hw).2.2 a₁).1) hab
    rcases h1 with h | h
    · have := ne_zero_on_pair hxy (f := β.flip x) (a := a₁)
        (fun w hw => ((hZ w hw).2.2 x).2) h
      simp only [LinearMap.flip_apply] at this
      exact this.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
    · have := ne_zero_on_pair hxy (f := β.flip y) (a := a₁)
        (fun w hw => ((hZ w hw).2.2 y).2) h
      simp only [LinearMap.flip_apply] at this
      exact this.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
  have s10 : ((koszulSign 1 0 : ℤ) : K) = 1 := by rw [koszulSign_zero_right]; simp
  have s0 : ∀ i, ((koszulSign 0 i : ℤ) : K) = 1 := fun i => by rw [koszulSign_zero_left]; simp
  have s0' : ∀ i, ((koszulSign i 0 : ℤ) : K) = 1 := fun i => by rw [koszulSign_zero_right]; simp
  have two : (2 : K) ≠ 0 := two_ne_zero
  have xxy := G1 _ _ _ _ _ hx hx _ hy
  have yyx := G1 _ _ _ _ _ hy hy _ hx
  have xyx := G1 _ _ _ _ _ hx hy _ hx
  have xyy := G1 _ _ _ _ _ hx hy _ hy
  simp only [s10, s0, one_mul] at xxy yyx xyx xyy
  rcases h01 s with rfl | rfl
  · have hβxy : β x y = 0 := hp1 1 0 x y hx hy (by decide)
    have hβyx : β y x = 0 := hp1 0 1 y x hy hx (by decide)
    rw [hβxy, zero_mul] at xyy
    rcases h01 t with rfl | rfl
    · -- Case 2.2
      have hlx := hp2 1 x hx (by decide)
      have hly : l₂ y ≠ 0 := hl₂.resolve_left (fun h => h hlx.1)
      by_cases hyy : β y y = 0
      · exfalso
        have hxx : β x x ≠ 0 := by
          rcases hβ with h | h | h | h
          exacts [h, absurd hβxy h, absurd hβyx h, absurd hyy h]
        rw [hlx.1, zero_mul] at xxy
        have hmy : m₂ y = 0 := (mul_eq_zero.1 xxy).resolve_left hxx
        have e1 := G2 _ _ _ _ hx hy
        rw [hlx.1, zero_mul, hmy, s0, zero_add, one_mul] at e1
        have hl₃x : l₃ x = 0 := (mul_eq_zero.1 e1.symm).resolve_right hly
        have hl₃y : l₃ y ≠ 0 := hl₃.resolve_left (fun h => h hl₃x)
        have e2 := G3 _ _ _ _ hy hy
        rw [hyy, mul_zero, hmy, mul_zero, add_zero] at e2
        exact (mul_ne_zero hl₃y hly) e2.symm
      · exact Or.inr ⟨y, hy, fun k hk hkn => Filtration.chain_even hP hA hxy hx hy
          (fun h => hyy ((hβ0 _ _).2 h)) ((hβ0 _ _).1 hβxy) hk hkn⟩
    · -- Case 2.1
      have hly := hp2 0 y hy (by decide)
      have hlx : l₂ x ≠ 0 := hl₂.resolve_right (fun h => h hly.1)
      have hyy : β y y = 0 := by
        have h := (mul_eq_zero.1 xyy.symm).resolve_left hlx
        rw [← two_mul] at h
        exact (mul_eq_zero.1 h).resolve_left two
      have hxx : β x x ≠ 0 := by
        rcases hβ with h | h | h | h
        exacts [h, absurd hβxy h, absurd hβyx h, absurd hyy h]
      exact Or.inl ⟨x, hx, fun k hk hkn => Filtration.chain_odd hP hA hxy hx hy
        (fun h => hxx ((hβ0 _ _).2 h)) ((hβ0 _ _).1 hβyx)
        (hβ1 _ _ _ (by rw [hly.1, mul_zero])) hk hkn⟩
  · -- `ε_2` is even
    exfalso
    have hxx : β x x = 0 := hp1 1 1 x x hx hx (by decide)
    have hyy : β y y = 0 := hp1 0 0 y y hy hy (by decide)
    rw [hxx, zero_mul] at xxy
    rw [hyy, zero_mul] at yyx
    have hS : β x y + β y x = 0 := by
      rcases hl₂ with h | h
      · exact (mul_eq_zero.1 xxy.symm).resolve_left h
      · rw [add_comm]; exact (mul_eq_zero.1 yyx.symm).resolve_left h
    have hβxy : β x y ≠ 0 := fun h => by
      rw [h, zero_add] at hS
      rcases hβ with h' | h' | h' | h'
      exacts [h' hxx, h' h, h' hS, h' hyy]
    rw [add_comm, hS, mul_zero] at xyx
    rw [hyy, add_zero, mul_zero] at xyy
    have hmx := (mul_eq_zero.1 xyx).resolve_left hβxy
    have hmy := (mul_eq_zero.1 xyy).resolve_left hβxy
    have e1 := G3 _ _ _ _ hx hx
    have e2 := G3 _ _ _ _ hy hy
    have e3 := G3 _ _ _ _ hx hy
    have e4 := G3 _ _ _ _ hy hx
    simp only [hmx, hmy, hxx, hyy, mul_zero, add_zero] at e1 e2 e3 e4
    have e5 : l₃ x * l₂ y + l₃ y * l₂ x = 0 := by
      rw [← e3, ← e4, ← mul_add, hS, mul_zero]
    rcases hl₂ with h | h
    · have h3x := (mul_eq_zero.1 e1.symm).resolve_right h
      rw [h3x, zero_mul, zero_add] at e5
      have h3y := (mul_eq_zero.1 e5).resolve_right h
      exact hl₃.elim (fun h' => h' h3x) (fun h' => h' h3y)
    · have h3y := (mul_eq_zero.1 e2.symm).resolve_right h
      rw [h3y, zero_mul, add_zero] at e5
      have h3x := (mul_eq_zero.1 e5).resolve_right h
      exact hl₃.elim (fun h' => h' h3x) (fun h' => h' h3y)

/-- Proposition (fs:prop:graded) for representatives: (A) or (B) holds. -/
theorem hasChain_or [CharZero K] (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (hn : 5 ≤ n) (hodd : P 1 ≠ ⊥) : HasChain P n 1 ∨ HasChain P n 0 := by
  obtain ⟨x, hx, hx2⟩ := exists_odd_not_mem hP hA (by omega) hodd
  obtain ⟨p, y, hy, hxy⟩ := exists_complement hP hA (by omega) hx2
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases h01 p with rfl | rfl
  · exact hasChain_of_odd_even hP hA hn hx hy hxy
  · exact Or.inl (hasChain_of_odd_odd hP hA hn hx hy hxy)

/-- Proposition (fs:prop:graded) for representatives: (A) and (B) exclude each other. -/
theorem not_hasChain_and (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hn : 5 ≤ n) :
    ¬ (HasChain P n 1 ∧ HasChain P n 0) := by
  rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
  have h1 := lpow_mem hP.isSuperalgebra hx (k := 3) (by omega)
  have h2 := lpow_mem hP.isSuperalgebra hy (k := 3) (by omega)
  have := parity_unique hP hA (k := 3) (by omega) (by omega) h1 h2 (lpow_mem_leftPow x (by omega))
    (hx' 3 (by omega) (by omega)) (lpow_mem_leftPow y (by omega)) (hy' 3 (by omega) (by omega))
  exact absurd this (by decide)

/-- Case (B): the odd elements of `Z²` are zero. -/
theorem HasChain.eq_zero_of_odd (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n)
    (hn : 5 ≤ n) (h : HasChain P n 0) {z : A} (hz : z ∈ P 1) (hz2 : z ∈ leftPow K A 2) :
    z = 0 := by
  obtain ⟨y, hy, hy'⟩ := h
  have hk : ∀ k, 2 ≤ k → z ∈ leftPow K A k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hz2
    | succ k hk ih =>
      by_cases hkn : k ≤ n - 1
      · by_contra hne
        have h2 := lpow_mem hP.isSuperalgebra hy (k := k) (by omega)
        rw [smul_zero] at h2
        exact absurd (parity_unique hP hA hk hkn hz h2 ih hne (lpow_mem_leftPow y (by omega))
          (hy' k (by omega) hkn)) (by decide)
      · rw [leftPow_eq_bot hA (by omega) (by omega : n ≤ k)] at ih
        rw [(Submodule.mem_bot K).1 ih]
        exact Submodule.zero_mem _
  have := hk n (by omega)
  rwa [leftPow_eq_bot hA (by omega) le_rfl, Submodule.mem_bot] at this

end ZinbielGradings
