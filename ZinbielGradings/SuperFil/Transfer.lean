import ZinbielGradings.SuperFil.Lift

/-!
# The effect of an isomorphism on the parameters (Section 5.5)

The computation in the proof of Proposition (fs:prop:iso): if `X = a e_1 + c f + …` and
`Y = b f + …` are the images of `e_1` and `f` under an isomorphism, then the parameters of the two
algebras are related by explicit formulas.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

/-- The products of the algebras `extTable K n c p q l₁ l₂ ω s` in a form without restrictions on
the indices: `E k` is `e_k` for `k < n` and `0` for `k ≥ n`, `f` is `e_n`. -/
structure ExtData (P : ZMod 2 → Submodule K A) (n : ℕ) (E : ℕ → A) (f : A) (l₁ l₂ ω : K) (s : ℕ) :
    Prop where
  zinbiel : IsZinbielSuperalgebra P
  filiform : IsFiliform K A n
  zero : ∀ k, n ≤ k → E k = 0
  one_mul : ∀ k, 1 ≤ k → E 1 * E k = E (k + 1)
  mul_last : ∀ k, 1 ≤ k → E k * f = 0
  last_one : f * E 1 = l₁ • E (n - 1)
  last_two : f * E 2 = l₂ • E (n - 1)
  last_mul : ∀ k, 3 ≤ k → f * E k = 0
  last_last : f * f = ω • E s
  leftPow_eq : ∀ k, 2 ≤ k → leftPow K A k = Submodule.span K (E '' Set.Icc k (n - 1))
  not_mem : ∀ k, 1 ≤ k → k ≤ n - 1 → E k ∉ leftPow K A (k + 1)
  decomp : ∀ x : A, ∃ a c : K, x - (a • E 1 + c • f) ∈ leftPow K A 2

namespace ExtData

variable {E : ℕ → A} {f : A} {l₁ l₂ ω : K} {s : ℕ}

theorem mem (h : ExtData P n E f l₁ l₂ ω s) {k : ℕ} (hk : 1 ≤ k) : E k ∈ leftPow K A k := by
  rcases hk.eq_or_lt with rfl | hk2
  · exact Filtration.mem_one _
  · by_cases hkn : k ≤ n - 1
    · rw [h.leftPow_eq k hk2]
      exact Submodule.subset_span ⟨k, ⟨le_rfl, hkn⟩, rfl⟩
    · rw [h.zero k (by omega)]
      exact Submodule.zero_mem _

theorem smul_eq_zero (h : ExtData P n E f l₁ l₂ ω s) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {d : K}
    (hd : d • E k ∈ leftPow K A (k + 1)) : d = 0 := by
  by_contra hd0
  exact h.not_mem k hk hkn ((Submodule.smul_mem_iff _ hd0).1 hd)

theorem smul_inj (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) {x y : K}
    (hxy : x • E (n - 1) = y • E (n - 1)) : x = y := by
  refine sub_eq_zero.1 (h.smul_eq_zero (by omega : 1 ≤ n - 1) le_rfl ?_)
  rw [sub_smul, hxy, sub_self]
  exact Submodule.zero_mem _

theorem mul_mem (h : ExtData P n E f l₁ l₂ ω s) {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hij : k ≤ i + j) {x y : A} (hx : x ∈ leftPow K A i) (hy : y ∈ leftPow K A j) :
    x * y ∈ leftPow K A k :=
  leftPow_anti hk hij (Filtration.mul_mem_of_eq h.zinbiel hi hj rfl hx hy)

theorem eq_zero (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) {k : ℕ} (hk : n ≤ k) {x : A}
    (hx : x ∈ leftPow K A k) : x = 0 := by
  rwa [Filtration.leftPow_eq_bot h.filiform (by omega) hk, Submodule.mem_bot] at hx

theorem mul_f (h : ExtData P n E f l₁ l₂ ω s) {z : A} (hz : z ∈ leftPow K A 2) : z * f = 0 := by
  rw [h.leftPow_eq 2 le_rfl] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, rfl⟩ := hz
    exact h.mul_last k (by have := hk.1; omega)
  | zero => exact zero_mul f
  | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul_assoc, hx, smul_zero]

theorem f_mul (h : ExtData P n E f l₁ l₂ ω s) {z : A} (hz : z ∈ leftPow K A 3) : f * z = 0 := by
  rw [h.leftPow_eq 3 (by omega)] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, rfl⟩ := hz
    exact h.last_mul k hk.1
  | zero => exact mul_zero f
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]

theorem f_mul' (h : ExtData P n E f l₁ 0 ω s) {z : A} (hz : z ∈ leftPow K A 2) : f * z = 0 := by
  rw [h.leftPow_eq 2 le_rfl] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, rfl⟩ := hz
    rcases hk.1.eq_or_lt with rfl | hk3
    · rw [h.last_two, zero_smul]
    · exact h.last_mul k hk3
  | zero => exact mul_zero f
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, hx, smul_zero]

theorem f_mul_E_mem (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    f * E m ∈ leftPow K A (m + 2) := by
  obtain rfl | rfl | hm3 : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  · rw [h.last_one]
    exact Submodule.smul_mem _ _ (leftPow_anti (by omega) (by omega : 1 + 2 ≤ n - 1)
      (h.mem (by omega)))
  · rw [h.last_two]
    exact Submodule.smul_mem _ _ (leftPow_anti (by omega) (by omega : 2 + 2 ≤ n - 1)
      (h.mem (by omega)))
  · rw [h.last_mul m hm3]
    exact Submodule.zero_mem _

section

variable {X Y : A} {a b c d : K}

theorem X_mul_f (h : ExtData P n E f l₁ l₂ ω s) (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) :
    X * f = (c * ω) • E s := by
  have h1 := h.mul_f hX
  rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, h.mul_last 1 le_rfl, h.last_last,
    smul_zero, zero_add, sub_eq_zero, smul_smul] at h1
  exact h1

theorem X_mul_E (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n)
    (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) {m : ℕ} (hm : 1 ≤ m) :
    X * E m - a • E (m + 1) ∈ leftPow K A (m + 2) := by
  have e : X * E m - a • E (m + 1) =
      (X - (a • E 1 + c • f)) * E m + c • (f * E m) := by
    rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, h.one_mul m hm]
    abel
  rw [e]
  exact add_mem (h.mul_mem (by omega) hm (by omega) (by omega) hX (h.mem hm))
    (Submodule.smul_mem _ _ (h.f_mul_E_mem hn hm))

theorem lpow_sub_mem (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) (hs : 4 ≤ s)
    (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) {k : ℕ} (hk : 2 ≤ k) :
    lpow X k - a ^ k • E k ∈ leftPow K A (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have e : lpow X 2 - a ^ 2 • E 2 = a • (X * E 1 - a • E (1 + 1)) + c • (X * f) +
        X * (X - (a • E 1 + c • f)) := by
      change X * X - _ = _
      simp only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_smul, pow_two]
      abel
    rw [e, h.X_mul_f hX]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (h.X_mul_E hn hX le_rfl))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (leftPow_anti (by omega)
        (by omega : 3 ≤ s) (h.mem (by omega))))))
      (h.mul_mem (by omega) (by omega) (by omega) (by omega) (Filtration.mem_one X) hX)
  | succ k hk ih =>
    have e : lpow X (k + 1) - a ^ (k + 1) • E (k + 1) =
        X * (lpow X k - a ^ k • E k) + a ^ k • (X * E k - a • E (k + 1)) := by
      rw [lpow_succ X (by omega)]
      simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, pow_succ]
      abel
    rw [e]
    exact add_mem (h.mul_mem (by omega) (by omega) (by omega) (by omega) (Filtration.mem_one X) ih)
      (Submodule.smul_mem _ _ (h.X_mul_E hn hX (by omega)))

theorem lpow_top (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) (hs : 4 ≤ s)
    (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) :
    lpow X (n - 1) = a ^ (n - 1) • E (n - 1) :=
  sub_eq_zero.1 (h.eq_zero hn (by omega) (h.lpow_sub_mem hn hs hX (by omega)))

/-- If `XY = 0`, then `Y = b f + κ e_{s-1} + …`, where `κ a = - b c ω`. -/
theorem exists_kappa (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) (hs : 4 ≤ s) (hsn : s < n)
    (ha : a ≠ 0) (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2)
    (hY : Y - (d • E 1 + b • f) ∈ leftPow K A 2) (hXY : X * Y = 0) :
    ∃ κ : K, κ * a + b * c * ω = 0 ∧ Y - b • f - κ • E (s - 1) ∈ leftPow K A s := by
  have hXw : X * (Y - b • f) = -((b * c * ω) • E s) := by
    rw [mul_sub, hXY, mul_smul_comm, h.X_mul_f hX, smul_smul, zero_sub, mul_assoc]
  have key : ∀ (m : ℕ) (d : K), (d * a) • E (m + 1) = X * (Y - b • f) -
      X * (Y - b • f - d • E m) - d • (X * E m - a • E (m + 1)) := by
    intro m d
    simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul]
    abel
  have hind : ∀ m, 1 ≤ m → m ≤ s - 1 → ∃ d : K, Y - b • f - d • E m ∈ leftPow K A (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine fun _ => ⟨d, ?_⟩
      rw [sub_sub, add_comm (b • f)]
      exact hY
    | succ m hm ih =>
      intro hms
      obtain ⟨d, hd⟩ := ih (by omega)
      have h1 : d * a = 0 := by
        refine h.smul_eq_zero (by omega : 1 ≤ m + 1) (by omega) ?_
        rw [key, hXw]
        exact sub_mem (sub_mem (neg_mem (Submodule.smul_mem _ _ (leftPow_anti (by omega)
          (by omega : m + 1 + 1 ≤ s) (h.mem (by omega)))))
          (h.mul_mem (by omega) (by omega) (by omega) (by omega) (Filtration.mem_one X) hd))
          (Submodule.smul_mem _ _ (h.X_mul_E hn hX hm))
      rw [(mul_eq_zero.1 h1).resolve_right ha, zero_smul, sub_zero] at hd
      exact Filtration.exists_smul_sub_mem h.filiform (by omega) (by omega) (h.mem (by omega))
        (h.not_mem _ (by omega) (by omega)) hd
  obtain ⟨κ, hκ⟩ := hind (s - 1) (by omega) le_rfl
  have hs1 : s - 1 + 1 = s := by omega
  refine ⟨κ, h.smul_eq_zero (by omega : 1 ≤ s) (by omega) ?_, by rwa [hs1] at hκ⟩
  have h1 := key (s - 1) κ
  have h2 := h.X_mul_E hn hX (by omega : 1 ≤ s - 1)
  rw [hXw, hs1] at h1
  rw [add_smul, h1]
  rw [hs1, show s - 1 + 2 = s + 1 by omega] at h2
  rw [hs1] at hκ
  have e : ∀ u v w : A, -u - v - w + u = -v - w := fun u v w => by abel
  rw [e]
  exact sub_mem (neg_mem (h.mul_mem (by omega) (by omega) (by omega) (by omega)
    (Filtration.mem_one X) hκ)) (Submodule.smul_mem _ _ h2)

theorem w_mem (h : ExtData P n E f l₁ l₂ ω s) (hs : 4 ≤ s) {w : A} {κ : K}
    (hw : w - κ • E (s - 1) ∈ leftPow K A s) : w ∈ leftPow K A (s - 1) := by
  rw [← sub_add_cancel w (κ • E (s - 1))]
  exact add_mem (leftPow_anti (by omega) (by omega) hw) (Submodule.smul_mem _ _ (h.mem (by omega)))

theorem Y_mul_Y (h : ExtData P n E f l₁ l₂ ω s) (hs : 4 ≤ s) {κ : K}
    (hκ : Y - b • f - κ • E (s - 1) ∈ leftPow K A s) :
    Y * Y - (b ^ 2 * ω) • E s ∈ leftPow K A (s + 1) := by
  have hw := h.w_mem hs hκ
  have h1 := h.mul_f (leftPow_anti (by omega) (by omega : 2 ≤ s - 1) hw)
  have h2 := h.f_mul (leftPow_anti (by omega) (by omega : 3 ≤ s - 1) hw)
  have h3 := h.mul_mem (by omega) (by omega) (by omega) (by omega : s + 1 ≤ s - 1 + (s - 1)) hw hw
  have e : Y * Y = (Y - b • f) * (Y - b • f) + b • ((Y - b • f) * f) + b • (f * (Y - b • f)) +
      b ^ 2 • (f * f) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, pow_two]
    abel
  rw [e, h1, h2, h.last_last, smul_smul, smul_zero, add_zero, add_zero, add_sub_cancel_right]
  exact h3

theorem Y_mul_XX (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) (hs : 4 ≤ s) (hns : n ≤ s + 2)
    (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) {κ : K}
    (hκ : Y - b • f - κ • E (s - 1) ∈ leftPow K A s) :
    Y * lpow X 2 = (a ^ 2 * b * l₂) • E (n - 1) + (a ^ 2 * κ) • (E (s - 1) * E 2) := by
  have hw := h.w_mem hs hκ
  have hv := h.lpow_sub_mem hn hs hX le_rfl
  have h1 := h.f_mul hv
  have h2 := h.eq_zero hn hns (h.mul_mem (by omega) (by omega) (by omega)
    (by omega : s + 2 ≤ s - 1 + 3) hw hv)
  have h3 := h.eq_zero hn hns (h.mul_mem (by omega) (by omega) (by omega)
    (by omega : s + 2 ≤ s + 2) hκ (h.mem (by omega : 1 ≤ 2)))
  have e : Y * lpow X 2 = (Y - b • f) * (lpow X 2 - a ^ 2 • E 2) +
      b • (f * (lpow X 2 - a ^ 2 • E 2)) + a ^ 2 • ((Y - b • f - κ • E (s - 1)) * E 2) +
      (a ^ 2 * κ) • (E (s - 1) * E 2) + (a ^ 2 * b) • (f * E 2) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      mul_comm b (a ^ 2)]
    abel
  rw [e, h1, h2, h3, h.last_two, smul_smul]
  simp only [smul_zero, zero_add]
  rw [add_comm]

theorem Y_mul_X (h : ExtData P n E f l₁ 0 ω (n - 1)) (hn : 5 ≤ n)
    (hX : X - (a • E 1 + c • f) ∈ leftPow K A 2) {κ : K}
    (hκ : Y - b • f - κ • E (n - 2) ∈ leftPow K A (n - 1)) :
    Y * X = (a * b * l₁ + b * c * ω) • E (n - 1) + (a * κ) • (E (n - 2) * E 1) := by
  have hw : Y - b • f ∈ leftPow K A (n - 2) := h.w_mem (by omega) hκ
  have h1 := h.f_mul' hX
  have h2 := h.eq_zero hn le_rfl (h.mul_mem (by omega) (by omega) (by omega)
    (by omega : n ≤ n - 2 + 2) hw hX)
  have h3 := h.eq_zero hn le_rfl (h.mul_mem (by omega) (by omega) (by omega)
    (by omega : n ≤ n - 1 + 1) hκ (h.mem le_rfl))
  have h4 := h.mul_f (leftPow_anti (by omega) (by omega : 2 ≤ n - 2) hw)
  have e : Y * X = (Y - b • f) * (X - (a • E 1 + c • f)) + b • (f * (X - (a • E 1 + c • f))) +
      a • ((Y - b • f - κ • E (n - 2)) * E 1) + c • ((Y - b • f) * f) +
      (a * κ) • (E (n - 2) * E 1) + (a * b) • (f * E 1) + (b * c) • (f * f) := by
    simp only [mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
      smul_smul, mul_comm b a, mul_comm c b]
    abel
  rw [e, h1, h2, h3, h4, h.last_one, h.last_last, smul_smul, smul_smul]
  simp only [smul_zero, zero_add, add_smul]
  abel

/-- `X = a e_1 + c f` and `Y = b f + κ e_{s-1}`, `κ a = - b c ω`, satisfy the hypotheses of Lemma
(fs:lem:normal). -/
theorem normalBasis (h : ExtData P n E f l₁ l₂ ω s) (hn : 5 ≤ n) (hs : 4 ≤ s) {q : ZMod 2} {κ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hκ : κ * a + b * c * ω = 0) (hX : a • E 1 + c • f ∈ P 1)
    (hY : b • f + κ • E (s - 1) ∈ P q) :
    NormalBasis P n q (a • E 1 + c • f) (b • f + κ • E (s - 1)) := by
  have hX0 : a • E 1 + c • f - (a • E 1 + c • f) ∈ leftPow K A 2 := by
    rw [sub_self]; exact Submodule.zero_mem _
  refine normalBasis_of_chain h.zinbiel h.filiform (by omega) hX hY (fun k hk hkn hmem => ?_) ?_ ?_
  · rcases hk.eq_or_lt with rfl | hk2
    · have hmem' : a • E 1 + c • f ∈ leftPow K A 2 := hmem
      have h1 : f * f = ω • E s := h.last_last
      have h2 := h.lpow_sub_mem hn hs hX0 le_rfl
      refine pow_ne_zero 2 ha (h.smul_eq_zero (k := 2) (by omega) (by omega) ?_)
      have h3 : lpow (a • E 1 + c • f) 2 ∈ leftPow K A 3 :=
        h.mul_mem (by omega) (by omega) (by omega) (by omega) (Filtration.mem_one _) hmem'
      have := sub_mem h3 h2
      rwa [sub_sub_cancel] at this
    · have h2 := sub_mem hmem (h.lpow_sub_mem hn hs hX0 hk2)
      rw [sub_sub_cancel] at h2
      exact pow_ne_zero k ha (h.smul_eq_zero hk hkn h2)
  · set V := Submodule.span K {a • E 1 + c • f, b • f + κ • E (s - 1)} ⊔ leftPow K A 2 with hV
    have hXV : a • E 1 + c • f ∈ V := Submodule.mem_sup_left (Submodule.subset_span (by simp))
    have hYV : b • f + κ • E (s - 1) ∈ V :=
      Submodule.mem_sup_left (Submodule.subset_span (by simp))
    have h2V : leftPow K A 2 ≤ V := le_sup_right
    have hfV : f ∈ V := by
      have := sub_mem hYV (Submodule.smul_mem _ κ (h2V (leftPow_anti (by omega)
        (by omega : 2 ≤ s - 1) (h.mem (by omega)))))
      rw [add_sub_cancel_right] at this
      exact (Submodule.smul_mem_iff _ hb).1 this
    have hEV : E 1 ∈ V := by
      have := sub_mem hXV (Submodule.smul_mem _ c hfV)
      rw [add_sub_cancel_right] at this
      exact (Submodule.smul_mem_iff _ ha).1 this
    intro x _
    obtain ⟨u, v, hx⟩ := h.decomp x
    rw [← sub_add_cancel x (u • E 1 + v • f)]
    exact add_mem (h2V hx) (add_mem (Submodule.smul_mem _ _ hEV) (Submodule.smul_mem _ _ hfV))
  · rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [h.mul_last 1 le_rfl, h.one_mul _ (by omega), h.last_last, h.last_mul _ (by omega),
      show s - 1 + 1 = s by omega]
    simp only [smul_zero, zero_add, add_zero, smul_smul]
    rw [← add_smul]
    refine (congrArg (· • E s) ?_).trans (zero_smul K (E s))
    rw [← hκ]
    ring

end

end ExtData

/-- An isomorphism maps `Z^k` to `Z^k`. -/
theorem map_mem_leftPow {B : Type*} [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B]
    [SMulCommClass K B B] (φ : A ≃ₐ[K] B) {k : ℕ} {x : A} (hx : x ∈ leftPow K A k) :
    φ x ∈ leftPow K B k := by
  induction k generalizing x with
  | zero => exact Submodule.mem_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Submodule.mem_top
    · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hle : leftPow K A (k + 1 + 1) ≤
          (leftPow K B (k + 1 + 1)).comap (φ : A →ₗ[K] B) := by
        refine Submodule.map₂_le.2 fun u _ v hv => ?_
        change φ (u * v) ∈ leftPow K B (k + 1 + 1)
        rw [map_mul]
        exact Submodule.apply_mem_map₂ _ Submodule.mem_top (ih hv)
      exact hle hx

theorem map_lpow' {B : Type*} [NonUnitalNonAssocRing B] [Module K B] (φ : A ≃ₐ[K] B) (x : A) {k : ℕ}
    (hk : 1 ≤ k) : φ (lpow x k) = lpow (φ x) k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [lpow_succ x hk, lpow_succ _ hk, map_mul, ih]

section Table

variable (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)

local notation "T" => extTable K n c p q l₁ l₂ ω s

/-- The vectors `e_k`, `k < n`, continued by zero. -/
def extE (k : ℕ) : (T).Alg :=
  if k < n then (T).vec k else 0

theorem extE_of_lt {k : ℕ} (hk : k < n) : extE c p q l₁ l₂ ω s k = (T).vec k := ite_eq_left hk

theorem extE_mul {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    extE c p q l₁ l₂ ω s i * extE c p q l₁ l₂ ω s j =
      (c i j : K) • extE (n := n) c p q l₁ l₂ ω s (i + j) := by
  by_cases hin : i < n
  · by_cases hjn : j < n
    · rw [extE_of_lt _ _ _ _ _ _ _ hin, extE_of_lt _ _ _ _ _ _ _ hjn]
      by_cases h : i + j < n
      · rw [extE_of_lt _ _ _ _ _ _ _ h, ext_mul _ _ _ _ _ _ _ hi hj h]
      · rw [ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega), extE, ite_eq_right h, smul_zero]
    · simp [extE, hjn, show ¬ i + j < n by omega]
  · simp [extE, hin, show ¬ i + j < n by omega]

theorem extTable_extData (hn : 5 ≤ n) (hc : ∀ j, 1 ≤ j → c 1 j = 1) (hs : 2 ≤ s) (hsn : s < n)
    (hP : IsZinbielSuperalgebra (T).parity) :
    ExtData (T).parity n (extE c p q l₁ l₂ ω s) ((T).vec n) l₁ l₂ ω s := by
  have hlt : ∀ {k}, k < n → extE c p q l₁ l₂ ω s k = (T).vec k :=
    fun hk => extE_of_lt _ _ _ _ _ _ _ hk
  have hZ : ∀ k, 2 ≤ k → leftPow K (T).Alg k = Submodule.span K ((T).vec '' Set.Icc k (n - 1)) :=
    fun k hk => ext_leftPow _ _ _ _ _ _ _ (by omega) hc hs hsn hk
  refine ⟨hP, ext_isFiliform _ _ _ _ _ _ _ (by omega) hc hs hsn, fun k hk => ite_eq_right
    (by omega), fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun k hk => ?_, ?_, fun k hk => ?_,
    fun k hk hkn => ?_, fun x => ?_⟩
  · rw [extE_mul _ _ _ _ _ _ _ le_rfl hk, hc k hk, Nat.cast_one, one_smul, add_comm]
  · by_cases h : k < n
    · rw [hlt h, ext_mul_last _ _ _ _ _ _ _ h]
    · rw [extE, ite_eq_right h, zero_mul]
  · rw [hlt (by omega), hlt (by omega), ext_last_mul_one _ _ _ _ _ _ _ (by omega)]
  · rw [hlt (by omega), hlt (by omega), ext_last_mul_two _ _ _ _ _ _ _ (by omega)]
  · by_cases h : k < n
    · rw [hlt h, ext_last_mul _ _ _ _ _ _ _ hk h]
    · rw [extE, ite_eq_right h, mul_zero]
  · rw [hlt hsn, ext_last_mul_last _ _ _ _ _ _ _ (by omega)]
  · rw [hZ k hk]
    congr 1
    exact Set.image_congr fun m hm => (hlt (by have := hm.2; omega)).symm
  · rw [hlt (by omega), hZ (k + 1) (by omega), Table.mem_span_vec_iff]
    intro h
    have := h k hk (by omega) (fun hm => by have := hm.1; omega)
    rw [Table.coord_vec, ite_eq_left ⟨hk, by omega, rfl⟩] at this
    exact one_ne_zero this
  · refine ⟨(T).coord 1 x, (T).coord n x, ?_⟩
    rw [hlt (by omega), hZ 2 le_rfl, Table.mem_span_vec_iff]
    intro k hk hkn hks
    rw [map_sub, map_add, map_smul, map_smul, Table.coord_vec, Table.coord_vec]
    obtain rfl | rfl : k = 1 ∨ k = n := by
      by_contra hne
      exact hks ⟨by omega, by omega⟩
    · simp [show 1 ≤ n by omega, show 1 ≠ n by omega]
    · simp [show 1 ≤ k by omega, show k ≠ 1 by omega]

theorem ext_vec_eq_lpow (hc : ∀ j, 1 ≤ j → c 1 j = 1) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (T).vec k = lpow ((T).vec 1) k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [lpow_succ _ hk, ← ih (by omega), ext_mul _ _ _ _ _ _ _ le_rfl hk (by omega), hc k hk,
      Nat.cast_one, one_smul, add_comm]

/-- The computation in the proof of Proposition (fs:prop:iso). -/
theorem ext_transfer {E : ℕ → A} {f : A} {l₁' l₂' ω' : K}
    (h : ExtData P n E f l₁' l₂' ω' s) (hn : 5 ≤ n) (hs : 4 ≤ s) (hsn : s < n) (hns : n ≤ s + 2)
    (hc : ∀ j, 1 ≤ j → c 1 j = 1) (φ : (T).Alg ≃ₐ[K] A) {a b r d : K}
    (hX : φ ((T).vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hY : φ ((T).vec n) - (d • E 1 + b • f) ∈ leftPow K A 2) :
    a ≠ 0 ∧ b ≠ 0 ∧ ω * a ^ s = b ^ 2 * ω' ∧ ∃ κ : K, κ * a + b * r * ω' = 0 ∧
      φ ((T).vec n) - b • f - κ • E (s - 1) ∈ leftPow K A s ∧
      (l₂ * a ^ (n - 1)) • E (n - 1) =
        (a ^ 2 * b * l₂') • E (n - 1) + (a ^ 2 * κ) • (E (s - 1) * E 2) := by
  have hv : ∀ {k}, 1 ≤ k → k < n → φ ((T).vec k) = lpow (φ ((T).vec 1)) k := fun hk hkn => by
    rw [ext_vec_eq_lpow _ _ _ _ _ _ _ hc hk hkn, map_lpow' φ _ hk]
  have htop := h.lpow_top hn hs hX
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_smul, ← hv (by omega) (by omega), map_eq_zero_iff φ φ.injective]
      at htop
    exact (T).vec_ne_zero (by omega) (by omega) htop
  have hXY : φ ((T).vec 1) * φ ((T).vec n) = 0 := by
    rw [← map_mul, ext_mul_last _ _ _ _ _ _ _ (by omega), map_zero]
  obtain ⟨κ, hκ, hκ'⟩ := h.exists_kappa hn hs hsn ha hX hY hXY
  refine ⟨ha, ?_, ?_, κ, hκ, hκ', ?_⟩
  · rintro rfl
    have h1 := h.w_mem hs hκ'
    rw [zero_smul, sub_zero] at h1
    have h2 := map_mem_leftPow φ.symm (leftPow_anti (by omega) (by omega : 2 ≤ s - 1) h1)
    rw [AlgEquiv.symm_apply_apply, ext_leftPow _ _ _ _ _ _ _ (by omega) hc (by omega) hsn le_rfl,
      Table.mem_span_vec_iff] at h2
    have := h2 n (by omega) le_rfl (fun hm => by have := hm.2; omega)
    rw [Table.coord_vec, ite_eq_left ⟨by omega, le_rfl, rfl⟩] at this
    exact one_ne_zero this
  · have h1 := h.Y_mul_Y hs hκ'
    rw [← map_mul, ext_last_mul_last _ _ _ _ _ _ _ (by omega), map_smul, hv (by omega) hsn] at h1
    have h2 := Submodule.smul_mem _ ω (h.lpow_sub_mem hn hs hX (by omega : 2 ≤ s))
    have h3 := sub_mem h1 h2
    rw [smul_sub, smul_smul, sub_sub_sub_cancel_left, ← sub_smul] at h3
    exact sub_eq_zero.1 (h.smul_eq_zero (by omega) (by omega) h3)
  · rw [← h.Y_mul_XX hn hs hns hX hκ', ← hv (by omega) (by omega), ← map_mul,
      ext_last_mul_two _ _ _ _ _ _ _ (by omega), map_smul, hv (by omega) (by omega), htop,
      smul_smul]

/-- The computation in the proof of Proposition (fs:prop:iso): the parameter `l₁`. -/
theorem ext_transfer_one {E : ℕ → A} {f : A} {l₁' ω' : K}
    (h : ExtData P n E f l₁' 0 ω' (n - 1)) (hn : 5 ≤ n)
    (hc : ∀ j, 1 ≤ j → c 1 j = 1) (φ : (extTable K n c p q l₁ 0 ω (n - 1)).Alg ≃ₐ[K] A)
    {a b r κ : K}
    (hX : φ ((extTable K n c p q l₁ 0 ω (n - 1)).vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hκ : φ ((extTable K n c p q l₁ 0 ω (n - 1)).vec n) - b • f - κ • E (n - 2) ∈
      leftPow K A (n - 1)) :
    (l₁ * a ^ (n - 1)) • E (n - 1) =
      (a * b * l₁' + b * r * ω') • E (n - 1) + (a * κ) • (E (n - 2) * E 1) := by
  rw [← h.Y_mul_X hn hX hκ, ← map_mul, ext_last_mul_one _ _ _ _ _ _ _ (by omega), map_smul,
    ext_vec_eq_lpow _ _ _ _ _ _ _ hc (by omega : 1 ≤ n - 1) (by omega), map_lpow' φ _ (by omega),
    h.lpow_top hn (by omega) hX, smul_smul]

end Table

end ZinbielGradings
