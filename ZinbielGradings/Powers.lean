import ZinbielGradings.Grading

/-!
# Iterated products

The elements `f_k(x)` (g:lem:powers), and the lemma showing that the multiplication of `NF_n` and
`NF^s_n` is forced by the Zinbiel superidentity (g:lem:forced).
-/

set_option linter.unusedSectionVars false

namespace ZinbielGradings

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- The structure constant `binom(i+j-1, j)` of `NF_n`, for `i, j ≥ 1`. -/
def cNF (i j : ℕ) : ℕ := (i + j - 1).choose j

/-- The structure constant `c(i, j)` of `NF^s_n`, for `i, j ≥ 1`. -/
def cNFs (i j : ℕ) : ℕ :=
  if i % 2 = 1 then (i / 2 + j / 2).choose (j / 2)
  else if j % 2 = 1 then 0 else (i / 2 + j / 2 - 1).choose (j / 2)

/-- The four cases of the definition of `c(i, j)`, as in the paper. -/
theorem cNFs_odd_even (k l : ℕ) (_ : 1 ≤ l) : cNFs (2 * k + 1) (2 * l) = (k + l).choose k := by
  have h₁ : (2 * k + 1) % 2 = 1 := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  have h₃ : 2 * l / 2 = l := by omega
  rw [cNFs, ite_eq_left h₁, h₂, h₃, Nat.choose_symm_add]

theorem cNFs_even_even (k l : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ l) :
    cNFs (2 * k) (2 * l) = (k + l - 1).choose l := by
  have h₁ : ¬ 2 * k % 2 = 1 := by omega
  have h₂ : ¬ 2 * l % 2 = 1 := by omega
  have h₃ : 2 * k / 2 = k := by omega
  have h₄ : 2 * l / 2 = l := by omega
  rw [cNFs, ite_eq_right h₁, ite_eq_right h₂, h₃, h₄]

theorem cNFs_odd_odd (k l : ℕ) : cNFs (2 * k + 1) (2 * l + 1) = (k + l).choose l := by
  have h₁ : (2 * k + 1) % 2 = 1 := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  have h₃ : (2 * l + 1) / 2 = l := by omega
  rw [cNFs, ite_eq_left h₁, h₂, h₃]

theorem cNFs_even_odd (k l : ℕ) (_ : 1 ≤ k) : cNFs (2 * k) (2 * l + 1) = 0 := by
  have h₁ : ¬ 2 * k % 2 = 1 := by omega
  have h₂ : (2 * l + 1) % 2 = 1 := by omega
  rw [cNFs, ite_eq_right h₁, ite_eq_left h₂]

/-- `f_1(x) = x`, `f_{k+1}(x) = (1/k) f_k(x) x` (and the junk value `f_0(x) = 0`). -/
def fpow (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] (x : A) : ℕ → A
  | 0 => 0
  | 1 => x
  | k + 2 => ((k + 1 : ℕ) : K)⁻¹ • (fpow K x (k + 1) * x)

/-- `f_k(x) x = k f_{k+1}(x)` for `k ≥ 1`. -/
theorem fpow_mul_self [CharZero K] (x : A) {k : ℕ} (hk : 1 ≤ k) :
    fpow K x k * x = (k : K) • fpow K x (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change _ = ((k + 1 : ℕ) : K) • (((k + 1 : ℕ) : K)⁻¹ • (fpow K x (k + 1) * x))
  rw [smul_inv_smul₀ this]

/-- Lemma (g:lem:powers), first part: `f_i(x) f_j(x) = binom(i+j-1, j) f_{i+j}(x)`. -/
theorem fpow_mul_fpow [CharZero K] (hA : IsZinbiel A) (x : A) {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) :
    fpow K x i * fpow K x j = ((i + j - 1).choose j : K) • fpow K x (i + j) := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction j generalizing i with
  | zero =>
    change fpow K x i * x = _
    rw [fpow_mul_self x hi]
    simp
  | succ j ih =>
    have h := hA (fpow K x i) (fpow K x (j + 1)) x
    have h1 := ih (i := 1) le_rfl
    change x * fpow K x (j + 1) = _ at h1
    rw [ih hi, h1, fpow_mul_self x (by omega : 1 ≤ j + 1), smul_mul_assoc,
      fpow_mul_self x (by omega : 1 ≤ i + (j + 1)), mul_smul_comm, mul_smul_comm, smul_smul] at h
    have e1 : (1 + (j + 1) - 1).choose (j + 1) = 1 := by
      rw [show 1 + (j + 1) - 1 = j + 1 by omega, Nat.choose_self]
    have e2 : 1 + (j + 1) = j + 1 + 1 := by omega
    rw [e1, e2, ← add_smul] at h
    have hne : ((j + 1 : ℕ) : K) + ((1 : ℕ) : K) ≠ 0 := by
      rw [← Nat.cast_add]; exact Nat.cast_ne_zero.2 (by omega)
    have hc : (i + (j + 1) - 1).choose (j + 1) * (i + (j + 1)) =
        (i + (j + 1 + 1) - 1).choose (j + 1 + 1) * (j + 1 + 1) := by
      have := Nat.add_one_mul_choose_eq (i + j) (j + 1)
      rw [show i + (j + 1) - 1 = i + j by omega, show i + (j + 1 + 1) - 1 = i + j + 1 by omega,
        show i + (j + 1) = i + j + 1 by omega, mul_comm]
      exact this
    have hc' : ((i + (j + 1) - 1).choose (j + 1) : K) * ((i + (j + 1) : ℕ) : K) =
        ((i + (j + 1 + 1) - 1).choose (j + 1 + 1) : K) * (((j + 1 : ℕ) : K) + ((1 : ℕ) : K)) := by
      exact_mod_cast hc
    rw [hc', mul_comm, mul_smul] at h
    exact (smul_right_injective A hne h).symm

/-- Lemma (g:lem:powers), second part: if `x ∈ A_g`, then `f_k(x) ∈ A_{kg}`. -/
theorem fpow_mem {P : ZMod 2 → Submodule K A} {G : Type*} [AddCommGroup G] (Γ : Grading P G)
    {x : A} {g : G} (hx : x ∈ Γ.comp g) {k : ℕ} (hk : 1 ≤ k) :
    fpow K x k ∈ Γ.comp (k • g) := by
  induction k, hk using Nat.le_induction with
  | base => simpa [fpow] using hx
  | succ k hk ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [succ_nsmul]
    exact Submodule.smul_mem _ _ (Γ.isGrading.mul_mem ih hx)

/-- `ℓ_1(u) = u`, `ℓ_{k+1}(u) = u ℓ_k(u)` (and the junk value `ℓ_0(u) = 0`). -/
def lpow {A : Type*} [NonUnitalNonAssocRing A] (u : A) : ℕ → A
  | 0 => 0
  | 1 => u
  | k + 2 => u * lpow u (k + 1)

theorem lpow_succ (u : A) {k : ℕ} (hk : 1 ≤ k) : lpow u (k + 1) = u * lpow u k := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

/-- If `u` is homogeneous of degree `g`, then `ℓ_k(u)` is homogeneous of degree `k g`. -/
theorem lpow_mem {ι : Type*} [AddCommMonoid ι] {𝒜 : ι → Submodule K A} (h𝒜 : IsGrading 𝒜)
    {u : A} {g : ι} (hu : u ∈ 𝒜 g) {k : ℕ} (hk : 1 ≤ k) : lpow u k ∈ 𝒜 (k • g) := by
  induction k, hk using Nat.le_induction with
  | base => simpa [lpow] using hu
  | succ k hk ih =>
    rw [lpow_succ u hk, succ_nsmul']
    exact h𝒜.mul_mem hu ih

/-- The superidentity for the elements `ℓ_k(u)`, `u` odd (g:eq:superidbasis). -/
theorem lpow_superid {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {u : A} (hu : u ∈ P 1) {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    lpow u i * lpow u j * lpow u k = lpow u i * (lpow u j * lpow u k) +
      (if j % 2 = 1 ∧ k % 2 = 1 then (-1 : ℤ) else 1) • (lpow u i * (lpow u k * lpow u j)) := by
  have h := hP.zinbiel (lpow_mem hP.isSuperalgebra hu hi) (lpow_mem hP.isSuperalgebra hu hj)
    (lpow_mem hP.isSuperalgebra hu hk)
  have odd : ∀ m : ℕ, m • (1 : ZMod 2) = 1 ↔ m % 2 = 1 := fun m => by
    rw [nsmul_one, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]
  simpa only [koszulSign, odd] using h

/-- Step 1 of the proof of (g:lem:forced). -/
theorem lpow_mul_one {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {u : A} (hu : u ∈ P 1) {i : ℕ} (hi : 1 ≤ i) :
    lpow u i * u = if i % 2 = 1 then lpow u (i + 1) else 0 := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h := lpow_superid hP hu (i := 1) (k := 1) le_rfl hi le_rfl
    change u * lpow u i * u = u * (lpow u i * u) + _ • (u * (u * lpow u i)) at h
    rw [← lpow_succ u hi, ih, ← lpow_succ u (by omega : 1 ≤ i + 1)] at h
    rw [h]
    by_cases hp : i % 2 = 1
    · have : ¬ (i + 1) % 2 = 1 := by omega
      simp [hp, this, ← lpow_succ u (by omega : 1 ≤ i + 1)]
    · have : (i + 1) % 2 = 1 := by omega
      simp [hp, this]

/-- Lemma (g:lem:forced), (A): if `e_1` is odd and `e_{k+1} = e_1 e_k`, then
`e_i e_j = c(i, j) e_{i+j}`. -/
theorem lpow_mul_lpow_of_odd {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {u : A} (hu : u ∈ P 1) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    lpow u i * lpow u j = (cNFs i j : K) • lpow u (i + j) := by
  -- right multiplication by odd elements (Step 2)
  have right : ∀ {i l : ℕ}, 1 ≤ i → 1 ≤ l →
      lpow u i * lpow u (2 * l + 1) = (lpow u i * u) * lpow u (2 * l) := by
    intro i l hi hl
    have h := lpow_superid hP hu (j := 1) (k := 2 * l) hi le_rfl (by omega)
    change lpow u i * u * _ = _ * (u * _) + _ • (_ * (_ * u)) at h
    rw [lpow_mul_one hP hu (by omega : 1 ≤ 2 * l),
      ite_eq_right (by omega : ¬ 2 * l % 2 = 1), mul_zero,
      smul_zero, add_zero, ← lpow_succ u (by omega : 1 ≤ 2 * l)] at h
    exact h.symm
  have even_odd : ∀ {k l : ℕ}, 1 ≤ k → lpow u (2 * k) * lpow u (2 * l + 1) = 0 := by
    intro k l hk
    have h0 : lpow u (2 * k) * u = 0 := by
      rw [lpow_mul_one hP hu (by omega), ite_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact h0
    · rw [right (by omega) hl, h0, zero_mul]
  -- left multiplication (Step 3)
  have left : ∀ {i l : ℕ}, 1 ≤ i → 1 ≤ l → lpow u (i + 1) * lpow u (2 * l) =
      u * (lpow u i * lpow u (2 * l)) + u * (lpow u (2 * l) * lpow u i) := by
    intro i l hi hl
    have h := lpow_superid hP hu (i := 1) (j := i) (k := 2 * l) le_rfl hi (by omega)
    rw [ite_eq_right (by omega), one_smul] at h
    rw [lpow_succ u hi]
    exact h
  induction hs : i + j using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
  subst hs
  have even_even : ∀ {k l : ℕ}, 1 ≤ l → 2 * k + 2 + 2 * l = i + j →
      lpow u (2 * k + 2) * lpow u (2 * l) =
        (cNFs (2 * k + 2) (2 * l) : K) • lpow u (2 * k + 2 + 2 * l) := by
    intro k l hl hs
    rw [left (i := 2 * k + 1) (by omega) hl, even_odd hl, mul_zero, add_zero,
      ih (2 * k + 1 + 2 * l) (by omega) (by omega) (by omega) rfl, mul_smul_comm,
      ← lpow_succ u (by omega), show 2 * k + 1 + 2 * l + 1 = 2 * k + 2 + 2 * l by omega,
      cNFs_odd_even k l hl, show 2 * k + 2 = 2 * (k + 1) by omega,
      cNFs_even_even (k + 1) l (by omega) hl, show k + 1 + l - 1 = k + l by omega,
      Nat.choose_symm_add]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact even_even (by omega) rfl
  · rw [even_odd (by omega), cNFs_even_odd k l (by omega), Nat.cast_zero, zero_smul]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [cNFs_odd_even 0 l (by omega), Nat.choose_zero_right, Nat.cast_one, one_smul,
        show 2 * 0 + 1 + 2 * l = 2 * l + 1 by omega, lpow_succ u hj]
      rfl
    · rw [left (i := 2 * k) (by omega) (by omega),
        ih (2 * k + 2 * l) (by omega) (by omega) hj rfl,
        ih (2 * l + 2 * k) (by omega) hj (by omega) rfl, add_comm (2 * l) (2 * k),
        mul_smul_comm, mul_smul_comm, ← add_smul, ← lpow_succ u (by omega),
        show 2 * k + 2 * l + 1 = 2 * k + 1 + 2 * l by omega, cNFs_even_even k l hk (by omega),
        cNFs_even_even l k (by omega) hk, cNFs_odd_even k l (by omega), ← Nat.cast_add]
      congr 2
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [show k + 1 + (l + 1) - 1 = k + l + 1 by omega,
        show l + 1 + (k + 1) - 1 = k + l + 1 by omega,
        show k + 1 + (l + 1) = k + l + 1 + 1 by omega, Nat.choose_succ_succ' (k + l + 1) k,
        Nat.choose_symm_of_eq_add (show k + l + 1 = l + 1 + k by omega)]
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · change lpow u (2 * k + 1) * u = _
      rw [lpow_mul_one hP hu hi, ite_eq_left (by omega), cNFs_odd_odd, Nat.choose_zero_right,
        Nat.cast_one, one_smul]
    · rw [right hi hl, lpow_mul_one hP hu hi, ite_eq_left (by omega),
        even_even (k := k) hl (by omega), cNFs_odd_odd, show 2 * k + 2 = 2 * (k + 1) by omega,
        cNFs_even_even (k + 1) l (by omega) hl, show k + 1 + l - 1 = k + l by omega,
        show 2 * (k + 1) + 2 * l = 2 * k + 1 + (2 * l + 1) by omega]

/-- Lemma (g:lem:forced), (B): if `e_1` is even and `e_{k+1} = e_1 e_k`, then
`e_i e_j = binom(i+j-1, j) e_{i+j}`. -/
theorem lpow_mul_lpow_of_even {P : ZMod 2 → Submodule K A} (hP : IsZinbielSuperalgebra P)
    {u : A} (hu : u ∈ P 0) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    lpow u i * lpow u j = ((i + j - 1).choose j : K) • lpow u (i + j) := by
  have hm : ∀ {k : ℕ}, 1 ≤ k → lpow u k ∈ P 0 := fun hk => by
    simpa using lpow_mem hP.isSuperalgebra hu hk
  induction hs : i + j using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
  subst hs
  rcases hi.eq_or_lt with rfl | hi'
  · rw [show 1 + j - 1 = j by omega, Nat.choose_self, Nat.cast_one, one_smul, add_comm,
      lpow_succ u hj]
    rfl
  · obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h := hP.zinbiel hu (hm (by omega : 1 ≤ i)) (hm hj)
    have h0 : koszulSign 0 0 = 1 := by decide
    rw [h0, one_smul, ← lpow_succ u (by omega), ih (i + j) (by omega) (by omega) hj rfl,
      ih (j + i) (by omega) hj (by omega) rfl, add_comm j i, mul_smul_comm, mul_smul_comm,
      ← add_smul, ← lpow_succ u (by omega), ← Nat.cast_add] at h
    rw [h, show i + 1 + j = i + j + 1 by omega]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [show i + (j + 1) - 1 = i + j by omega, show i + (j + 1) + 1 - 1 = i + j + 1 by omega,
      Nat.choose_succ_succ' (i + j) j, Nat.choose_symm_add, add_comm]

/-- Automorphisms commute with `f_k`. -/
theorem map_fpow (f : A ≃ₐ[K] A) (x : A) : ∀ k, f (fpow K x k) = fpow K (f x) k
  | 0 => map_zero f
  | 1 => rfl
  | k + 2 => by
    simp only [fpow, map_smul, map_mul, map_fpow f x (k + 1)]

/-- `f_k(c x) = c^k f_k(x)`. -/
theorem fpow_smul (c : K) (x : A) : ∀ k, fpow K (c • x) k = c ^ k • fpow K x k
  | 0 => by simp [fpow]
  | 1 => by simp [fpow]
  | k + 2 => by
    simp only [fpow, fpow_smul c x (k + 1), smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

end ZinbielGradings
