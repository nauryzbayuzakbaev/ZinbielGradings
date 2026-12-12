import ZinbielGradings.NullFiliform
import ZinbielGradings.Partitions

/-!
# Automorphisms of the filiform Zinbiel algebras (Section 3)

The algebras `F_1^n`, `F_2^n`, `F_3^n` are treated simultaneously as the algebra `F_{β,γ}` with
`e_n e_1 = β e_{n-1}`, `e_n e_n = γ e_{n-1}` (proof of g:lem:normalF). This file contains the
computations in `F_{β,γ}` and (g:prop:autF).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

/-- A linear map on the algebra of a table is determined by the images of `e_1, …, e_n`. -/
theorem Table.hom_ext {K : Type*} [Field K] {n : ℕ} {T : Table K n} {M : Type*} [AddCommMonoid M]
    [Module K M] {f g : T.Alg →ₗ[K] M} (h : ∀ k, 1 ≤ k → k ≤ n → f (T.vec k) = g (T.vec k)) :
    f = g :=
  T.e.ext fun i => by
    rw [← T.vec_succ]
    exact h _ (by omega) (by omega)

/-- The algebra `F_{β,γ}` (proof of g:lem:normalF): `e_1, …, e_{n-1}` multiply as in `NF_{n-1}`,
`e_n e_1 = β e_{n-1}`, `e_n e_n = γ e_{n-1}`, and the other products with `e_n` are zero. -/
abbrev Fil (K : Type*) [Field K] (n : ℕ) (β γ : K) : Table K n :=
  extTable K n cNF (fun _ => 0) 0 β 0 γ (n - 1)

theorem F1_eq (K : Type*) [Field K] (n : ℕ) : F1 K n = Fil K n 0 0 := rfl
theorem F2_eq (K : Type*) [Field K] (n : ℕ) : F2 K n = Fil K n 1 0 := rfl
theorem F3_eq (K : Type*) [Field K] (n : ℕ) : F3 K n = Fil K n 0 1 := rfl

namespace Fil

variable {K : Type*} [Field K] {n : ℕ} {β γ : K}

/-- The three pairs `(β, γ)` that give `F_1^n`, `F_2^n`, `F_3^n`. -/
def IsF (β γ : K) : Prop := (β = 0 ∧ γ = 0) ∨ (β = 1 ∧ γ = 0) ∨ (β = 0 ∧ γ = 1)

theorem isF1 : IsF (0 : K) 0 := Or.inl ⟨rfl, rfl⟩
theorem isF2 : IsF (1 : K) 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
theorem isF3 : IsF (0 : K) 1 := Or.inr (Or.inr ⟨rfl, rfl⟩)

/-! ### Parity and products -/

theorem parity_eq : (Fil K n β γ).parity = trivialParity K (Fil K n β γ).Alg := by
  have hp : ∀ i, (Fil K n β γ).par i = 0 := fun i => by simp [extTable, Table.ofNat]
  funext p
  ext x
  change (∀ i, (Fil K n β γ).par i ≠ p → x i = 0) ↔ x ∈ trivialParity K (Fil K n β γ).Alg p
  simp only [hp]
  by_cases h : p = 0
  · subst h; simp [trivialParity]
  · simp only [trivialParity, h, ite_false, Submodule.mem_bot, ne_eq, Ne.symm h, not_false_eq_true,
      forall_const]
    exact ⟨fun hx => funext hx, fun hx i => congrFun hx i⟩

theorem superAut_eq_top : superAut (Fil K n β γ).parity = ⊤ := by
  rw [parity_eq]
  exact superAut_trivialParity

theorem isSuperalgebra : IsSuperalgebra (Fil K n β γ).parity := by
  rw [parity_eq]
  exact isSuperalgebra_trivialParity

theorem mem_parity_zero (x : (Fil K n β γ).Alg) : x ∈ (Fil K n β γ).parity 0 := by
  rw [parity_eq]
  simp [trivialParity]

/-- `e_m` for `m ≤ n - 1` and `0` for `m ≥ n`: the basis of the copy of `NF_{n-1}`. -/
def V (K : Type*) [Field K] (n : ℕ) (β γ : K) (m : ℕ) : (Fil K n β γ).Alg :=
  if m < n then (Fil K n β γ).vec m else 0

local notation "T" => Fil K n β γ

theorem V_of_lt {m : ℕ} (h : m < n) : V K n β γ m = (T).vec m := by simp [V, h]
theorem V_of_le {m : ℕ} (h : n ≤ m) : V K n β γ m = 0 := by simp [V, not_lt.2 h]

theorem vec_mul_vec {i j : ℕ} (hi : 1 ≤ i) (hin : i < n) (hj : 1 ≤ j) (hjn : j < n) :
    (T).vec i * (T).vec j = (cNF i j : K) • V K n β γ (i + j) := by
  by_cases h : i + j < n
  · rw [V_of_lt h]; exact ext_mul _ _ _ _ _ _ _ hi hj h
  · rw [V_of_le (by omega), smul_zero]
    exact ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega)

theorem vec_mul_last {i : ℕ} (hi : i < n) : (T).vec i * (T).vec n = 0 :=
  ext_mul_last _ _ _ _ _ _ _ hi

theorem last_mul_one (hn : 4 ≤ n) : (T).vec n * (T).vec 1 = β • (T).vec (n - 1) :=
  ext_last_mul_one _ _ _ _ _ _ _ hn

theorem last_mul {j : ℕ} (hn : 4 ≤ n) (hj : 2 ≤ j) (hjn : j < n) : (T).vec n * (T).vec j = 0 := by
  rcases hj.eq_or_lt with rfl | hj
  · exact (ext_last_mul_two _ _ _ _ _ _ _ hn).trans (zero_smul _ _)
  · exact ext_last_mul _ _ _ _ _ _ _ hj hjn

theorem last_mul_last (hn : 4 ≤ n) : (T).vec n * (T).vec n = γ • (T).vec (n - 1) :=
  ext_last_mul_last _ _ _ _ _ _ _ hn

theorem vec_ne_zero {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (T).vec k ≠ 0 := by
  rw [(T).vec_eq_e hk hkn]
  exact (T).e.ne_zero _

/-- `u e_n = γ c_n(u) e_{n-1}`. -/
theorem mul_last (hn : 4 ≤ n) (u : (T).Alg) :
    u * (T).vec n = (γ * (T).coord n u) • (T).vec (n - 1) := by
  have : LinearMap.mulRight K ((T).vec n) =
      (γ • (T).coord n).smulRight ((T).vec (n - 1)) := by
    refine Table.hom_ext fun k hk hkn => ?_
    simp only [LinearMap.mulRight_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      Table.coord_vec, smul_eq_mul]
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [vec_mul_last hkn, ite_eq_right (by omega), mul_zero, zero_smul]
    · rw [last_mul_last hn, ite_eq_left ⟨hk, le_rfl, rfl⟩, mul_one]
  exact LinearMap.congr_fun this u

/-- `e_n u = (β c_1(u) + γ c_n(u)) e_{n-1}`. -/
theorem last_mul' (hn : 4 ≤ n) (u : (T).Alg) :
    (T).vec n * u = (β * (T).coord 1 u + γ * (T).coord n u) • (T).vec (n - 1) := by
  have : LinearMap.mulLeft K ((T).vec n) =
      (β • (T).coord 1 + γ • (T).coord n).smulRight ((T).vec (n - 1)) := by
    refine Table.hom_ext fun k hk hkn => ?_
    simp only [LinearMap.mulLeft_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.add_apply, Table.coord_vec, smul_eq_mul]
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [ite_eq_right (show ¬ (1 ≤ n ∧ n ≤ n ∧ n = k) by omega)]
      rcases hk.eq_or_lt with rfl | hk
      · rw [last_mul_one hn, ite_eq_left ⟨le_rfl, by omega, rfl⟩]; simp
      · rw [last_mul hn hk hkn, ite_eq_right (by omega)]; simp
    · rw [last_mul_last hn, ite_eq_right (by omega), ite_eq_left ⟨hk, le_rfl, rfl⟩]; simp
  exact LinearMap.congr_fun this u

/-- (g:eq:em): `u e_{n-1} = 0`. -/
theorem mul_pred (hn : 4 ≤ n) (u : (T).Alg) : u * (T).vec (n - 1) = 0 := by
  have : LinearMap.mulRight K ((T).vec (n - 1)) = 0 := by
    refine Table.hom_ext fun k hk hkn => ?_
    rw [LinearMap.mulRight_apply, LinearMap.zero_apply]
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [vec_mul_vec hk hkn (by omega) (by omega), V_of_le (by omega), smul_zero]
    · exact last_mul hn (by omega) (by omega)
  exact LinearMap.congr_fun this u

/-- (g:eq:em): `e_{n-1} u = 0`. -/
theorem pred_mul (hn : 4 ≤ n) (u : (T).Alg) : (T).vec (n - 1) * u = 0 := by
  have : LinearMap.mulLeft K ((T).vec (n - 1)) = 0 := by
    refine Table.hom_ext fun k hk hkn => ?_
    rw [LinearMap.mulLeft_apply, LinearMap.zero_apply]
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [vec_mul_vec (by omega) (by omega) hk hkn, V_of_le (by omega), smul_zero]
    · exact vec_mul_last (by omega)
  exact LinearMap.congr_fun this u

/-! ### The subspace `⟨e_{n-1}, e_n⟩` -/

/-- The subspace `W = ⟨e_{n-1}, e_n⟩`. -/
def W (K : Type*) [Field K] (n : ℕ) (β γ : K) : Submodule K (Fil K n β γ).Alg :=
  Submodule.span K ((Fil K n β γ).vec '' {n - 1, n})

theorem mem_W_iff (w : (T).Alg) :
    w ∈ W K n β γ ↔ ∀ k, 1 ≤ k → k < n - 1 → (T).coord k w = 0 := by
  rw [W, Table.mem_span_vec_iff]
  constructor
  · intro h k hk hkn
    exact h k hk (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
  · intro h k hk hkn hkS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkS
    exact h k hk (by omega)

theorem last_mem_W : (T).vec n ∈ W K n β γ := Submodule.subset_span ⟨n, by simp, rfl⟩

theorem eq_of_mem_W (hn : 4 ≤ n) {w : (T).Alg} (hw : w ∈ W K n β γ) :
    w = (T).coord (n - 1) w • (T).vec (n - 1) + (T).coord n w • (T).vec n := by
  refine Table.ext_coord _ fun k hk hkn => ?_
  rw [map_add, map_smul, map_smul, Table.coord_vec, Table.coord_vec]
  obtain h | rfl | rfl : k < n - 1 ∨ k = n - 1 ∨ k = n := by omega
  · rw [(mem_W_iff w).1 hw k hk h, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · rw [ite_eq_left ⟨hk, hkn, rfl⟩, ite_eq_right (by omega)]
    simp
  · rw [ite_eq_right (by omega), ite_eq_left ⟨hk, hkn, rfl⟩]
    simp

/-- (g:eq:xy): `x w = γ c_n(x) c_n(w) e_{n-1}` for `w ∈ W`. -/
theorem mul_of_mem_W (hn : 4 ≤ n) (x : (T).Alg) {w : (T).Alg} (hw : w ∈ W K n β γ) :
    x * w = (γ * (T).coord n x * (T).coord n w) • (T).vec (n - 1) := by
  conv_lhs => rw [eq_of_mem_W hn hw]
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_pred hn, mul_last hn, smul_zero, zero_add,
    smul_smul, mul_comm]

/-- (g:eq:xy): `w x = c_n(w) (β c_1(x) + γ c_n(x)) e_{n-1}` for `w ∈ W`. -/
theorem mul_of_mem_W' (hn : 4 ≤ n) {w : (T).Alg} (hw : w ∈ W K n β γ) (x : (T).Alg) :
    w * x = ((T).coord n w * (β * (T).coord 1 x + γ * (T).coord n x)) • (T).vec (n - 1) := by
  conv_lhs => rw [eq_of_mem_W hn hw]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, pred_mul hn, last_mul' hn, smul_zero, zero_add,
    smul_smul]

theorem coord_V (k m : ℕ) :
    (T).coord k (V K n β γ m) = if 1 ≤ k ∧ k < n ∧ k = m then 1 else 0 := by
  by_cases h : m < n
  · rw [V_of_lt h, Table.coord_vec]
    exact if_congr (by omega) rfl rfl
  · rw [V_of_le (by omega), map_zero, ite_eq_right (by omega)]

/-- `c_{k+1}(e_1 w) = c_k(w)` for `1 ≤ k ≤ n - 2`. -/
theorem coord_one_mul {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (w : (T).Alg) :
    (T).coord (k + 1) ((T).vec 1 * w) = (T).coord k w := by
  have : (T).coord (k + 1) ∘ₗ LinearMap.mulLeft K ((T).vec 1) = (T).coord k := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rcases hjn.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec le_rfl (by omega) hj hjn, cNF_one, Nat.cast_one, one_smul, coord_V,
        Table.coord_vec]
      exact if_congr (by omega) rfl rfl
    · rw [vec_mul_last (by omega), map_zero, Table.coord_vec, ite_eq_right (by omega)]
  exact LinearMap.congr_fun this w

/-- `c_{k+1}(w e_1) = k c_k(w)` for `1 ≤ k ≤ n - 2`, if `β = 0`. -/
theorem coord_mul_one (hn : 4 ≤ n) (hβ : β = 0) {k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    (w : (T).Alg) : (T).coord (k + 1) (w * (T).vec 1) = k * (T).coord k w := by
  have : (T).coord (k + 1) ∘ₗ LinearMap.mulRight K ((T).vec 1) = (k : K) • (T).coord k := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      Table.coord_vec]
    rcases hjn.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec hj hjn le_rfl (by omega), cNF, Nat.add_sub_cancel, Nat.choose_one_right,
        map_smul, coord_V, smul_eq_mul]
      by_cases h : k = j
      · subst h
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [last_mul_one hn, hβ, zero_smul, map_zero, ite_eq_right (by omega), mul_zero]
  exact LinearMap.congr_fun this w

/-- `c_3(w e_2) = c_1(w)` and `c_3(e_2 w) = 2 c_1(w)`. -/
theorem coord_three (hn : 4 ≤ n) (w : (T).Alg) : (T).coord 3 (w * (T).vec 2) = (T).coord 1 w ∧
    (T).coord 3 ((T).vec 2 * w) = 2 * (T).coord 1 w := by
  have h1 : (T).coord 3 ∘ₗ LinearMap.mulRight K ((T).vec 2) = (T).coord 1 := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, Table.coord_vec]
    rcases hjn.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec hj hjn (by omega) (by omega), map_smul, coord_V, smul_eq_mul]
      rcases hj.eq_or_lt with rfl | hj
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), cNF_one]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
    · rw [last_mul hn le_rfl (by omega), map_zero, ite_eq_right (by omega)]
  have h2 : (T).coord 3 ∘ₗ LinearMap.mulLeft K ((T).vec 2) = (2 : K) • (T).coord 1 := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul,
      Table.coord_vec]
    rcases hjn.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec (by omega) (by omega) hj hjn, map_smul, coord_V, smul_eq_mul]
      rcases hj.eq_or_lt with rfl | hj
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show cNF 2 1 = 2 by decide]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero]
    · rw [vec_mul_last (by omega), map_zero, ite_eq_right (by omega), mul_zero]
  exact ⟨LinearMap.congr_fun h1 w, LinearMap.congr_fun h2 w⟩

/-- For `γ = 0` (that is, for `F_1^n`, `F_2^n`) the right annihilator is `⟨e_{n-1}, e_n⟩`. -/
theorem rightAnnihilator_eq (hn : 4 ≤ n) (hγ : γ = 0) :
    rightTransporter (K := K) (Set.univ : Set (T).Alg) ⊥ = W K n β γ := by
  ext w
  constructor
  · intro hw
    refine (mem_W_iff w).2 fun k hk hkn => ?_
    have h0 : (T).vec 1 * w = 0 := (Submodule.mem_bot K).1 (hw _ trivial)
    rw [← coord_one_mul hk (by omega), h0, map_zero]
  · intro hw s _
    rw [Submodule.mem_bot, mul_of_mem_W hn s hw, hγ, zero_mul, zero_mul, zero_smul]

/-- For `β = 0` (in particular for `F_3^n`) the commutative centre is `⟨e_{n-1}, e_n⟩`. -/
theorem center_eq [CharZero K] (hn : 4 ≤ n) (hβ : β = 0) :
    commutant K (Set.univ : Set (T).Alg) = W K n β γ := by
  ext w
  constructor
  · intro hw
    refine (mem_W_iff w).2 fun k hk hkn => ?_
    rcases hk.eq_or_lt with rfl | hk'
    · have h := congrArg ((T).coord 3) (hw ((T).vec 2) trivial)
      rw [(coord_three hn w).1, (coord_three hn w).2] at h
      linear_combination -h
    · have h := congrArg ((T).coord (k + 1)) (hw ((T).vec 1) trivial)
      rw [coord_mul_one hn hβ hk (by omega), coord_one_mul hk (by omega)] at h
      have h' : ((k : K) - 1) * (T).coord k w = 0 := by linear_combination h
      refine (mul_eq_zero.1 h').resolve_left fun h0 => ?_
      have : (k : K) = ((1 : ℕ) : K) := by push_cast; linear_combination h0
      have := Nat.cast_injective this
      omega
  · intro hw s _
    rw [mul_of_mem_W hn s hw, mul_of_mem_W' hn hw, hβ]
    congr 1
    ring

/-- For `F_3^n`: `{w | w W = 0} = ⟨e_1, …, e_{n-1}⟩`. -/
theorem leftTransporter_W (hn : 4 ≤ n) (hγ : γ ≠ 0) (w : (T).Alg) :
    w ∈ leftTransporter (K := K) (W K n β γ : Set (T).Alg) ⊥ ↔ (T).coord n w = 0 := by
  constructor
  · intro hw
    have h : w * (T).vec n = 0 := (Submodule.mem_bot K).1 (hw _ last_mem_W)
    rw [mul_last hn, smul_eq_zero] at h
    exact (mul_eq_zero.1 (h.resolve_right (vec_ne_zero (by omega) (by omega)))).resolve_left hγ
  · intro hw s hs
    rw [Submodule.mem_bot, mul_of_mem_W hn w hs, hw, mul_zero, zero_mul, zero_smul]

/-! ### The elements `f_k(u)` (g:eq:fkF) -/

/-- The subspaces `Z_m = ⟨e_m, …, e_{n-1}⟩`. -/
def Z (K : Type*) [Field K] (n : ℕ) (β γ : K) (m : ℕ) : Submodule K (Fil K n β γ).Alg :=
  Submodule.span K ((Fil K n β γ).vec '' Set.Icc m (n - 1))

theorem mem_Z_iff {m : ℕ} (x : (T).Alg) : x ∈ Z K n β γ m ↔
    ∀ k, 1 ≤ k → k ≤ n → k < m ∨ k = n → (T).coord k x = 0 := by
  rw [Z, Table.mem_span_vec_iff]
  refine forall_congr' fun k => forall₂_congr fun hk hkn => ?_
  rw [Set.mem_Icc]
  exact imp_congr_left (by omega)

theorem Z_anti {m m' : ℕ} (h : m ≤ m') : Z K n β γ m' ≤ Z K n β γ m :=
  Submodule.span_mono (Set.image_mono fun _ hk => ⟨le_trans h hk.1, hk.2⟩)

theorem V_mem_Z {m k : ℕ} (h : m ≤ k) : V K n β γ k ∈ Z K n β γ m := by
  by_cases hk : k < n
  · rw [V_of_lt hk]
    exact Submodule.subset_span ⟨k, ⟨h, by omega⟩, rfl⟩
  · rw [V_of_le (by omega)]
    exact Submodule.zero_mem _

theorem Z_eq_bot {m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : Z K n β γ m = ⊥ := by
  rw [Z, Set.Icc_eq_empty (by omega), Set.image_empty, Submodule.span_empty]

/-- The subspace `⟨e_2, …, e_n⟩`. -/
def H (K : Type*) [Field K] (n : ℕ) (β γ : K) : Submodule K (Fil K n β γ).Alg :=
  Submodule.span K ((Fil K n β γ).vec '' Set.Icc 2 n)

theorem mem_H_iff (hn : 1 ≤ n) (x : (T).Alg) : x ∈ H K n β γ ↔ (T).coord 1 x = 0 := by
  rw [H, Table.mem_span_vec_iff]
  constructor
  · intro h
    exact h 1 le_rfl hn (by simp)
  · intro h k hk hkn hkS
    rw [Set.mem_Icc] at hkS
    obtain rfl : k = 1 := by omega
    exact h

theorem mul_mem_of_span {S S' : Set ℕ} {X : Submodule K (T).Alg}
    (h : ∀ i ∈ S, ∀ j ∈ S', (T).vec i * (T).vec j ∈ X) {x y : (T).Alg}
    (hx : x ∈ Submodule.span K ((T).vec '' S)) (hy : y ∈ Submodule.span K ((T).vec '' S')) :
    x * y ∈ X := by
  have : Submodule.map₂ (LinearMap.mul K (T).Alg) (Submodule.span K ((T).vec '' S))
      (Submodule.span K ((T).vec '' S')) ≤ X := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact h i hi j hj
  exact this (Submodule.apply_mem_map₂ (LinearMap.mul K (T).Alg) hx hy)

theorem mem_span_univ (x : (T).Alg) : x ∈ Submodule.span K ((T).vec '' Set.Icc 1 n) := by
  rw [Table.span_vec_eq_top]; trivial

theorem mul_mem_Z {m : ℕ} (hm : 1 ≤ m) {x : (T).Alg} (hx : x ∈ Z K n β γ m) (y : (T).Alg) :
    x * y ∈ Z K n β γ (m + 1) := by
  refine mul_mem_of_span (fun i hi j hj => ?_) hx (mem_span_univ y)
  simp only [Set.mem_Icc] at hi hj
  rcases hj.2.lt_or_eq with hjn | rfl
  · rw [vec_mul_vec (by omega) (by omega) hj.1 hjn]
    exact Submodule.smul_mem _ _ (V_mem_Z (by omega))
  · rw [vec_mul_last (by omega)]
    exact Submodule.zero_mem _

theorem V_mul_mem_Z {k : ℕ} (hk : 1 ≤ k) {y : (T).Alg} (hy : y ∈ H K n β γ) :
    V K n β γ k * y ∈ Z K n β γ (k + 2) := by
  by_cases hkn : k < n
  · rw [V_of_lt hkn]
    refine mul_mem_of_span (S := {k}) (fun i hi j hj => ?_) (Submodule.subset_span ⟨k, rfl, rfl⟩) hy
    simp only [Set.mem_Icc, Set.mem_singleton_iff] at hi hj
    subst hi
    rcases hj.2.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec hk hkn (by omega) hjn]
      exact Submodule.smul_mem _ _ (V_mem_Z (by omega))
    · rw [vec_mul_last (by omega)]
      exact Submodule.zero_mem _
  · rw [V_of_le (by omega), zero_mul]
    exact Submodule.zero_mem _

theorem H_mul_mem_Z (hn : 4 ≤ n) {x : (T).Alg} (hx : x ∈ H K n β γ) (y : (T).Alg) :
    x * y ∈ Z K n β γ 3 := by
  refine mul_mem_of_span (fun i hi j hj => ?_) hx (mem_span_univ y)
  simp only [Set.mem_Icc] at hi hj
  have hpred : (T).vec (n - 1) ∈ Z K n β γ 3 :=
    Submodule.subset_span ⟨n - 1, ⟨by omega, le_rfl⟩, rfl⟩
  rcases hi.2.lt_or_eq with hin | rfl
  · rcases hj.2.lt_or_eq with hjn | rfl
    · rw [vec_mul_vec (by omega) hin hj.1 hjn]
      exact Submodule.smul_mem _ _ (V_mem_Z (by omega))
    · rw [vec_mul_last hin]
      exact Submodule.zero_mem _
  · rw [last_mul' hn]
    exact Submodule.smul_mem _ _ hpred

theorem V_mul_one (hn : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    V K n β γ k * (T).vec 1 = (k : K) • V K n β γ (k + 1) := by
  by_cases hkn : k < n
  · rw [V_of_lt hkn, vec_mul_vec hk hkn le_rfl (by omega), cNF, Nat.add_sub_cancel,
      Nat.choose_one_right]
  · rw [V_of_le (by omega), V_of_le (by omega), zero_mul, smul_zero]

theorem sub_mem_H (hn : 1 ≤ n) (u : (T).Alg) : u - (T).coord 1 u • (T).vec 1 ∈ H K n β γ := by
  rw [mem_H_iff hn, map_sub, map_smul, Table.coord_vec, ite_eq_left ⟨le_rfl, hn, rfl⟩]
  simp

/-- (g:eq:fkF): `f_k(u) ∈ a_1^k e_k + ⟨e_{k+1}, …, e_{n-1}⟩` for `k ≥ 2` (`e_k` is replaced by `0`
for `k ≥ n`). -/
theorem fpow_sub_mem [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) {k : ℕ} (hk : 2 ≤ k) :
    fpow K u k - (T).coord 1 u ^ k • V K n β γ k ∈ Z K n β γ (k + 1) := by
  set a := (T).coord 1 u with ha
  set r := u - a • (T).vec 1 with hr
  have hrH : r ∈ H K n β γ := sub_mem_H (by omega) u
  have hu : u = a • (T).vec 1 + r := by rw [hr]; abel
  have hV1 : V K n β γ 1 = (T).vec 1 := V_of_lt (by omega)
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 : fpow K u 2 = u * u := by
      change ((0 + 1 : ℕ) : K)⁻¹ • (u * u) = _
      simp
    have h11 : (T).vec 1 * (T).vec 1 = V K n β γ 2 := by
      have := V_mul_one (K := K) (β := β) (γ := γ) hn (k := 1) le_rfl
      rwa [hV1, Nat.cast_one, one_smul] at this
    have e1 : u * u = a • ((T).vec 1 * u) + r * u := by
      rw [← smul_mul_assoc, ← add_mul, ← hu]
    have e2 : (T).vec 1 * u = a • V K n β γ 2 + V K n β γ 1 * r := by
      rw [hV1, ← h11, ← mul_smul_comm, ← mul_add, ← hu]
    have e : u * u - a ^ 2 • V K n β γ 2 = a • (V K n β γ 1 * r) + r * u := by
      rw [e1, e2]
      module
    rw [h2, e]
    exact add_mem (Submodule.smul_mem _ _ (V_mul_mem_Z le_rfl hrH)) (H_mul_mem_Z hn hrH u)
  | succ k hk ih =>
    set w := fpow K u k - a ^ k • V K n β γ k with hw
    have hF : fpow K u k = a ^ k • V K n β γ k + w := by rw [hw]; abel
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hFu := fpow_mul_self (K := K) u (by omega : 1 ≤ k)
    have hVu : V K n β γ k * u = (a * k) • V K n β γ (k + 1) + V K n β γ k * r := by
      rw [mul_smul, ← V_mul_one hn (by omega), ← mul_smul_comm, ← mul_add, ← hu]
    have e : (k : K) • (fpow K u (k + 1) - a ^ (k + 1) • V K n β γ (k + 1)) =
        a ^ k • (V K n β γ k * r) + w * u := by
      rw [smul_sub, ← hFu, hF, add_mul, smul_mul_assoc, hVu]
      module
    have hm : (k : K) • (fpow K u (k + 1) - a ^ (k + 1) • V K n β γ (k + 1)) ∈
        Z K n β γ (k + 1 + 1) := by
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (V_mul_mem_Z (by omega) hrH))
        (mul_mem_Z (by omega) ih u)
    have := Submodule.smul_mem _ (k : K)⁻¹ hm
    rwa [inv_smul_smul₀ hk0] at this

theorem fpow_mem_Z [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) {k : ℕ} (hk : 2 ≤ k) :
    fpow K u k ∈ Z K n β γ k := by
  have h := add_mem (Z_anti (Nat.le_succ k) (fpow_sub_mem hn u hk))
    (Submodule.smul_mem _ ((T).coord 1 u ^ k) (V_mem_Z (le_refl k)))
  rwa [sub_add_cancel] at h

/-- (g:eq:fkF): `f_k(u) = 0` for `k > n - 1`. -/
theorem fpow_eq_zero [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) {k : ℕ} (hk : n ≤ k) :
    fpow K u k = 0 := by
  have h := fpow_mem_Z hn u (by omega : 2 ≤ k)
  rwa [Z_eq_bot (by omega) hk, Submodule.mem_bot] at h

/-- `f_{n-1}(u) = a_1^{n-1} e_{n-1}`. -/
theorem fpow_pred [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) :
    fpow K u (n - 1) = (T).coord 1 u ^ (n - 1) • (T).vec (n - 1) := by
  have h := fpow_sub_mem hn u (by omega : 2 ≤ n - 1)
  rwa [Z_eq_bot (by omega) (by omega), Submodule.mem_bot, sub_eq_zero, V_of_lt (by omega)] at h

theorem coord_one_fpow [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) {k : ℕ} (hk : 2 ≤ k) :
    (T).coord 1 (fpow K u k) = 0 :=
  (mem_Z_iff _).1 (fpow_mem_Z hn u hk) 1 le_rfl (by omega) (by omega)

theorem coord_last_fpow [CharZero K] (hn : 4 ≤ n) (u : (T).Alg) {k : ℕ} (hk : 2 ≤ k) :
    (T).coord n (fpow K u k) = 0 :=
  (mem_Z_iff _).1 (fpow_mem_Z hn u hk) n (by omega) le_rfl (by omega)

/-- `e_k = f_k(e_1)` for `k ≤ n - 1` (after g:def:fil). -/
theorem vec_eq_fpow [CharZero K] (hn : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (T).vec k = fpow K ((T).vec 1) k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := fpow_mul_self (K := K) ((T).vec 1) hk
    rw [← ih (by omega), ← V_of_lt (K := K) (β := β) (γ := γ) (by omega : k < n), V_mul_one hn hk,
      V_of_lt hkn] at h
    exact smul_right_injective _ hk0 h

/-! ### Automorphisms (g:prop:autF) -/

theorem isZinbiel (hn : 4 ≤ n) : IsZinbiel (T).Alg := extNF_isZinbiel K n hn _ _ _ _

/-- Existence of automorphisms (g:prop:autF, g:lem:normalF): if `u` and `y ∈ ⟨e_{n-1}, e_n⟩`
satisfy `c_1(u) ≠ 0`, `c_n(y) ≠ 0` and the relations of the proof of (g:prop:autF), then
`e_k ↦ f_k(u)` (`k ≤ n - 1`), `e_n ↦ y` is an automorphism. -/
theorem exists_aut [CharZero K] (hn : 4 ≤ n) {u y : (T).Alg} (ha : (T).coord 1 u ≠ 0)
    (hy : y ∈ W K n β γ) (hb : (T).coord n y ≠ 0)
    (h1 : γ * (T).coord n u * (T).coord n y = 0)
    (h2 : (T).coord n y * (β * (T).coord 1 u + γ * (T).coord n u) =
      β * (T).coord 1 u ^ (n - 1))
    (h3 : γ * (T).coord n y * (T).coord n y = γ * (T).coord 1 u ^ (n - 1)) :
    ∃ φ ∈ superAut (T).parity, (∀ k, 1 ≤ k → k < n → φ ((T).vec k) = fpow K u k) ∧
      φ ((T).vec n) = y := by
  set a := (T).coord 1 u
  let g : ℕ → (T).Alg := fun k => if k = n then y else fpow K u k
  have hgn : g n = y := by simp [g]
  have hg : ∀ k, k < n → g k = fpow K u k := fun k hk => by simp [g, hk.ne]
  let b : Fin n → (T).Alg := fun i => g ((i : ℕ) + 1)
  set S := Submodule.span K (Set.range b)
  have hb' : ∀ k, 1 ≤ k → k ≤ n → g k ∈ S := fun k hk hkn =>
    Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp only [b]; congr 1; omega⟩
  have hV : ∀ k, 2 ≤ k → k < n → (T).vec k ∈ S := by
    intro k
    induction hd : n - k using Nat.strong_induction_on generalizing k with
    | _ d ih =>
    intro hk hkn
    have hZ : Z K n β γ (k + 1) ≤ S := by
      rw [Z, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [Set.mem_Icc] at hj
      exact ih (n - j) (by omega) j rfl (by omega) (by omega)
    have h := hZ (fpow_sub_mem hn u hk)
    rw [V_of_lt hkn] at h
    have h' := sub_mem (hb' k (by omega) hkn.le) h
    rw [hg k hkn, sub_sub_cancel] at h'
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ ha)).1 h'
  have hVn : (T).vec n ∈ S := by
    have h := sub_mem (hb' n (by omega) le_rfl)
      (Submodule.smul_mem _ ((T).coord (n - 1) y) (hV (n - 1) (by omega) (by omega)))
    rw [hgn] at h
    have e : y - (T).coord (n - 1) y • (T).vec (n - 1) = (T).coord n y • (T).vec n :=
      sub_eq_iff_eq_add'.2 (eq_of_mem_W hn hy)
    rw [e] at h
    exact (Submodule.smul_mem_iff _ hb).1 h
  have hH : H K n β γ ≤ S := by
    rw [H, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [Set.mem_Icc] at hj
    rcases hj.2.lt_or_eq with h | rfl
    · exact hV j hj.1 h
    · exact hVn
  have hV1 : (T).vec 1 ∈ S := by
    have h := sub_mem (hb' 1 le_rfl (by omega)) (hH (sub_mem_H (by omega) u))
    rw [hg 1 (by omega), show fpow K u 1 = u from rfl, sub_sub_cancel] at h
    exact (Submodule.smul_mem_iff _ ha).1 h
  have hspan : ⊤ ≤ S := by
    rw [← (T).span_vec_eq_top, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rcases hk.1.eq_or_lt with rfl | hk1
    · exact hV1
    · exact hH (Submodule.subset_span ⟨k, ⟨hk1, hk.2⟩, rfl⟩)
  have hcard : Fintype.card (Fin n) = finrank K (T).Alg := by
    rw [finrank_eq_card_basis (T).e]
  let e' := basisOfTopLeSpanOfCardEqFinrank b hspan hcard
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  let L : (T).Alg ≃ₗ[K] (T).Alg := (T).e.equiv e' (Equiv.refl _)
  have hL : ∀ k, 1 ≤ k → k ≤ n → L ((T).vec k) = g k := fun k hk hkn => by
    rw [(T).vec_eq_e hk hkn]
    simp only [L, Basis.equiv_apply, Equiv.refl_apply, he', b]
    congr 1
    omega
  have hLV : ∀ m, 1 ≤ m → L (V K n β γ m) = fpow K u m := fun m hm => by
    by_cases h : m < n
    · rw [V_of_lt h, hL m hm h.le, hg m h]
    · rw [V_of_le (by omega), map_zero, fpow_eq_zero hn u (by omega)]
  have hLp : L ((T).vec (n - 1)) = a ^ (n - 1) • (T).vec (n - 1) := by
    rw [hL _ (by omega) (by omega), hg _ (by omega), fpow_pred hn u]
  have hmulL : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      L ((T).vec i * (T).vec j) = g i * g j := by
    intro i j hi hin hj hjn
    rcases hin.lt_or_eq with hin' | hin' <;> rcases hjn.lt_or_eq with hjn' | hjn'
    · rw [vec_mul_vec hi hin' hj hjn', map_smul, hLV _ (by omega), hg i hin', hg j hjn',
        fpow_mul_fpow (isZinbiel hn) u hi hj]
      rfl
    · rw [hjn', vec_mul_last hin', map_zero, hgn, hg i hin', mul_of_mem_W hn _ hy]
      rcases hi.eq_or_lt with rfl | hi
      · rw [show fpow K u 1 = u from rfl, h1, zero_smul]
      · rw [coord_last_fpow hn u hi, mul_zero, zero_mul, zero_smul]
    · rw [hin', hgn, hg j hjn', mul_of_mem_W' hn hy]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show fpow K u 1 = u from rfl, h2, last_mul_one hn, map_smul, hLp, smul_smul]
      · rw [coord_last_fpow hn u hj, coord_one_fpow hn u hj, last_mul hn hj hjn']
        simp
    · rw [hin', hjn', hgn, mul_of_mem_W hn _ hy, h3, last_mul_last hn, map_smul, hLp, smul_smul]
  have hrepr : ∀ x i, e'.repr (L x) i = (T).e.repr x i := fun x i => by
    have : e'.repr.toLinearMap ∘ₗ L.toLinearMap = (T).e.repr.toLinearMap :=
      (T).e.ext fun i => by simp [L]
    exact DFunLike.congr_fun (LinearMap.congr_fun this x) i
  have hmul : ∀ i j k, e'.repr (e' i * e' j) k = (T).e.repr ((T).e i * (T).e j) k := by
    intro i j k
    rw [he', he', ← (T).vec_succ, ← (T).vec_succ, ← hrepr,
      hmulL _ _ (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨φ, hφ, hφe⟩ := exists_aut_of_same_table isSuperalgebra (T).e e' hmul (fun _ => 0)
    (fun _ => mem_parity_zero _) (fun _ => mem_parity_zero _)
  have hφg : ∀ k, 1 ≤ k → k ≤ n → φ ((T).vec k) = g k := fun k hk hkn => by
    rw [(T).vec_eq_e hk hkn, hφe, he']
    simp only [b]
    congr 1
    omega
  exact ⟨φ, hφ, fun k hk hkn => (hφg k hk hkn.le).trans (hg k hkn),
    (hφg n (by omega) le_rfl).trans hgn⟩

/-- Proposition (g:prop:autF): `f(e_k) = f_k(f(e_1))` for `k ≤ n - 1`. -/
theorem aut_apply_vec [CharZero K] (hn : 4 ≤ n) (f : (T).Alg ≃ₐ[K] (T).Alg) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) : f ((T).vec k) = fpow K (f ((T).vec 1)) k := by
  rw [vec_eq_fpow hn hk hkn, map_fpow]

/-- Proposition (g:prop:autF): `f(e_k) ∈ a^k e_k + ⟨e_{k+1}, …, e_{n-1}⟩` for `2 ≤ k ≤ n - 1`,
where `a = c_1(f(e_1))`. -/
theorem aut_apply_vec_sub_mem [CharZero K] (hn : 4 ≤ n) (f : (T).Alg ≃ₐ[K] (T).Alg) {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    f ((T).vec k) - (T).coord 1 (f ((T).vec 1)) ^ k • (T).vec k ∈
      Submodule.span K ((T).vec '' Set.Icc (k + 1) (n - 1)) := by
  rw [aut_apply_vec hn f (by omega) (by omega)]
  have := fpow_sub_mem hn (f ((T).vec 1)) hk
  rwa [V_of_lt (by omega)] at this

/-- Proposition (g:prop:autF): an automorphism is determined by `(f(e_1), f(e_n))`. -/
theorem aut_ext [CharZero K] (hn : 4 ≤ n) {f g : (T).Alg ≃ₐ[K] (T).Alg}
    (h1 : f ((T).vec 1) = g ((T).vec 1)) (h2 : f ((T).vec n) = g ((T).vec n)) : f = g := by
  refine AlgEquiv.toLinearMap_injective (Table.hom_ext fun k hk hkn => ?_)
  simp only [AlgEquiv.toLinearMap_apply]
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [aut_apply_vec hn f hk hkn, aut_apply_vec hn g hk hkn, h1]
  · exact h2

/-- The subspace `⟨e_{n-1}, e_n⟩` is invariant under automorphisms; in particular it contains
`f(e_n)` (proof of g:prop:autF). -/
theorem aut_last_mem_W [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (f : (T).Alg ≃ₐ[K] (T).Alg) :
    f ((T).vec n) ∈ W K n β γ := by
  have hγ : γ = 0 ∨ β = 0 := by rcases h with h | h | h <;> simp [h]
  rcases hγ with hγ | hβ
  · subst hγ
    rw [← rightAnnihilator_eq hn rfl]
    intro s _
    rw [Submodule.mem_bot]
    refine f.symm.injective ?_
    rw [map_mul, f.symm_apply_apply, map_zero, mul_of_mem_W hn _ last_mem_W]
    simp
  · rw [← center_eq hn hβ]
    intro s _
    refine f.symm.injective ?_
    have hmem := last_mem_W (K := K) (n := n) (β := β) (γ := γ)
    rw [← center_eq hn hβ] at hmem
    rw [map_mul, map_mul, f.symm_apply_apply]
    exact hmem _ trivial

/-- Proposition (g:prop:autF): `a ≠ 0`. -/
theorem aut_coord_one_ne_zero [CharZero K] (hn : 4 ≤ n) (h : IsF β γ)
    (f : (T).Alg ≃ₐ[K] (T).Alg) : (T).coord 1 (f ((T).vec 1)) ≠ 0 := by
  intro h0
  have hall : (T).coord 1 ∘ₗ f.toLinearMap = 0 := by
    refine Table.hom_ext fun k hk hkn => ?_
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.zero_apply]
    rcases hk.eq_or_lt with rfl | hk
    · exact h0
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [aut_apply_vec hn f (by omega) hkn, coord_one_fpow hn _ hk]
    · exact (mem_W_iff _).1 (aut_last_mem_W hn h f) 1 le_rfl (by omega)
  have := LinearMap.congr_fun hall (f.symm ((T).vec 1))
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, f.apply_symm_apply, Table.coord_vec,
    ite_eq_left ⟨le_rfl, by omega, rfl⟩] at this
  exact one_ne_zero this

/-- Proposition (g:prop:autF): `b_n ≠ 0`. -/
theorem aut_coord_last_ne_zero [CharZero K] (hn : 4 ≤ n) (h : IsF β γ)
    (f : (T).Alg ≃ₐ[K] (T).Alg) : (T).coord n (f ((T).vec n)) ≠ 0 := by
  intro h0
  have ha := aut_coord_one_ne_zero hn h f
  have e1 := eq_of_mem_W hn (aut_last_mem_W hn h f)
  rw [h0, zero_smul, add_zero] at e1
  have e2 : f ((T).vec (n - 1)) = _ :=
    (aut_apply_vec hn f (by omega) (by omega)).trans (fpow_pred hn _)
  set a := (T).coord 1 (f ((T).vec 1))
  set b := (T).coord (n - 1) (f ((T).vec n))
  have e3 : f (a ^ (n - 1) • (T).vec n - b • (T).vec (n - 1)) = 0 := by
    rw [map_sub, map_smul, map_smul, e1, e2, smul_smul, smul_smul, mul_comm, sub_self]
  have e4 := congrArg ((T).coord n) ((map_eq_zero_iff f f.injective).1 e3)
  rw [map_sub, map_smul, map_smul, Table.coord_vec, Table.coord_vec,
    ite_eq_left ⟨by omega, le_rfl, rfl⟩, ite_eq_right (by omega), map_zero] at e4
  exact pow_ne_zero (n - 1) ha (by simpa using e4)

/-- The relations in the proof of (g:prop:autF). -/
theorem aut_relations [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (f : (T).Alg ≃ₐ[K] (T).Alg) :
    γ * (T).coord n (f ((T).vec 1)) * (T).coord n (f ((T).vec n)) = 0 ∧
    (T).coord n (f ((T).vec n)) * (β * (T).coord 1 (f ((T).vec 1)) +
      γ * (T).coord n (f ((T).vec 1))) = β * (T).coord 1 (f ((T).vec 1)) ^ (n - 1) ∧
    γ * (T).coord n (f ((T).vec n)) * (T).coord n (f ((T).vec n)) =
      γ * (T).coord 1 (f ((T).vec 1)) ^ (n - 1) := by
  have hW := aut_last_mem_W hn h f
  have hv : (T).vec (n - 1) ≠ 0 := vec_ne_zero (by omega) (by omega)
  have e2 : f ((T).vec (n - 1)) = _ :=
    (aut_apply_vec hn f (by omega) (by omega)).trans (fpow_pred hn _)
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg f (vec_mul_last (K := K) (β := β) (γ := γ) (by omega : 1 < n))
    rw [map_mul, map_zero, mul_of_mem_W hn _ hW] at this
    exact (smul_eq_zero.1 this).resolve_right hv
  · have := congrArg f (last_mul_one (K := K) (β := β) (γ := γ) hn)
    rw [map_mul, map_smul, e2, mul_of_mem_W' hn hW, smul_smul] at this
    exact smul_left_injective K hv this
  · have := congrArg f (last_mul_last (K := K) (β := β) (γ := γ) hn)
    rw [map_mul, map_smul, e2, mul_of_mem_W hn _ hW, smul_smul] at this
    exact smul_left_injective K hv this

/-- The position of `e_k` in the ordered basis `(e_1, e_n, e_2, …, e_{n-1})`. -/
def pos (n k : ℕ) : ℕ := if k = 1 then 0 else if k = n then 1 else k

/-- Proposition (g:prop:autF): in the ordered basis `(e_1, e_n, e_2, …, e_{n-1})` the matrix of an
automorphism is lower triangular with the diagonal `(a, b_n, a^2, …, a^{n-1})`. -/
theorem aut_triangular [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (f : (T).Alg ≃ₐ[K] (T).Alg) :
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → pos n i < pos n j →
      (T).coord i (f ((T).vec j)) = 0) ∧
    ∀ k, 1 ≤ k → k < n → (T).coord k (f ((T).vec k)) = (T).coord 1 (f ((T).vec 1)) ^ k := by
  constructor
  · intro i j hi hin hj hjn hij
    unfold pos at hij
    rcases hjn.lt_or_eq with hjn | rfl
    · have hj2 : 2 ≤ j := by
        by_contra hlt
        obtain rfl : j = 1 := by omega
        simp at hij
      rw [aut_apply_vec hn f hj hjn]
      refine (mem_Z_iff _).1 (fpow_mem_Z hn _ hj2) i hi hin ?_
      split_ifs at hij <;> omega
    · refine (mem_W_iff _).1 (aut_last_mem_W hn h f) i hi ?_
      split_ifs at hij <;> omega
  · intro k hk hkn
    rcases hk.eq_or_lt with rfl | hk
    · rw [pow_one]
    · have h := (mem_Z_iff _).1 (fpow_sub_mem hn (f ((T).vec 1)) hk) k (by omega) hkn.le (by omega)
      rw [map_sub, map_smul, coord_V, ite_eq_left ⟨by omega, hkn, rfl⟩, sub_eq_zero, smul_eq_mul,
        mul_one] at h
      rw [aut_apply_vec hn f (by omega) hkn, h]

/-- The diagonal entries of an automorphism are non-zero (the hypothesis of g:lem:partition). -/
theorem aut_diag_ne_zero [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) :
    ∀ φ ∈ superAut (T).parity, ∀ i : Fin n, (T).e.repr (φ ((T).e i)) i ≠ 0 := by
  intro φ _ i
  rw [Table.repr_e, ← (T).vec_succ]
  by_cases hi : (i : ℕ) + 1 = n
  · rw [hi]
    exact aut_coord_last_ne_zero hn h φ
  · rw [(aut_triangular hn h φ).2 _ (by omega) (by omega)]
    exact pow_ne_zero _ (aut_coord_one_ne_zero hn h φ)

theorem smul_add_smul_mem_W (b' b : K) :
    b' • (T).vec (n - 1) + b • (T).vec n ∈ W K n β γ :=
  add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨n - 1, by simp, rfl⟩))
    (Submodule.smul_mem _ _ last_mem_W)

theorem coord_last_smul_add_smul (hn : 4 ≤ n) (b' b : K) :
    (T).coord n (b' • (T).vec (n - 1) + b • (T).vec n) = b := by
  rw [map_add, map_smul, map_smul, Table.coord_vec, Table.coord_vec, ite_eq_right (by omega),
    ite_eq_left ⟨by omega, le_rfl, rfl⟩]
  simp

/-- Proposition (g:prop:autF) for the three algebras simultaneously. -/
theorem exists_aut_iff [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (u y : (T).Alg) :
    (∃ f : (T).Alg ≃ₐ[K] (T).Alg, f ((T).vec 1) = u ∧ f ((T).vec n) = y) ↔
      (T).coord 1 u ≠ 0 ∧ ∃ b' b : K, b ≠ 0 ∧ y = b' • (T).vec (n - 1) + b • (T).vec n ∧
        γ * (T).coord n u * b = 0 ∧
        b * (β * (T).coord 1 u + γ * (T).coord n u) = β * (T).coord 1 u ^ (n - 1) ∧
        γ * b * b = γ * (T).coord 1 u ^ (n - 1) := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    exact ⟨aut_coord_one_ne_zero hn h f, _, _, aut_coord_last_ne_zero hn h f,
      eq_of_mem_W hn (aut_last_mem_W hn h f), aut_relations hn h f⟩
  · rintro ⟨ha, b', b, hb, rfl, h1, h2, h3⟩
    have hc := coord_last_smul_add_smul (K := K) (β := β) (γ := γ) hn b' b
    obtain ⟨φ, -, hφ, hφn⟩ := exists_aut hn ha (smul_add_smul_mem_W b' b) (by rwa [hc])
      (by rwa [hc]) (by rwa [hc]) (by rwa [hc])
    exact ⟨φ, hφ 1 le_rfl (by omega), hφn⟩

end Fil

open Fil

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Proposition (g:prop:autF), `F_1^n`: there is an automorphism with `f(e_1) = u = ∑ a_k e_k` and
`f(e_n) = y` iff `a_1 ≠ 0` and `y = b_{n-1} e_{n-1} + b_n e_n` with `b_n ≠ 0`. -/
theorem F1.exists_aut_iff (hn : 4 ≤ n) (u y : (F1 K n).Alg) :
    (∃ f : (F1 K n).Alg ≃ₐ[K] (F1 K n).Alg, f ((F1 K n).vec 1) = u ∧ f ((F1 K n).vec n) = y) ↔
      (F1 K n).coord 1 u ≠ 0 ∧
        ∃ b' b : K, b ≠ 0 ∧ y = b' • (F1 K n).vec (n - 1) + b • (F1 K n).vec n := by
  refine (Fil.exists_aut_iff hn isF1 u y).trans (and_congr_right fun _ => ?_)
  refine exists_congr fun b' => exists_congr fun b => and_congr_right fun _ => ?_
  simp only [zero_mul, mul_zero, add_zero, and_true]
  exact Iff.rfl

/-- Proposition (g:prop:autF), `F_2^n`: there is an automorphism with `f(e_1) = u = ∑ a_k e_k` and
`f(e_n) = y` iff `a = a_1 ≠ 0` and `y = b_{n-1} e_{n-1} + a^{n-2} e_n`. -/
theorem F2.exists_aut_iff (hn : 4 ≤ n) (u y : (F2 K n).Alg) :
    (∃ f : (F2 K n).Alg ≃ₐ[K] (F2 K n).Alg, f ((F2 K n).vec 1) = u ∧ f ((F2 K n).vec n) = y) ↔
      (F2 K n).coord 1 u ≠ 0 ∧ ∃ b' : K, y = b' • (F2 K n).vec (n - 1) +
        (F2 K n).coord 1 u ^ (n - 2) • (F2 K n).vec n := by
  refine (Fil.exists_aut_iff hn isF2 u y).trans (and_congr_right fun ha => ?_)
  refine exists_congr fun b' => ?_
  have key : ∀ b : K, b * (1 * (F2 K n).coord 1 u + 0 * (F2 K n).coord n u) =
      1 * (F2 K n).coord 1 u ^ (n - 1) ↔ b = (F2 K n).coord 1 u ^ (n - 2) := by
    intro b
    rw [show n - 1 = n - 2 + 1 by omega, pow_succ, one_mul, one_mul, zero_mul, add_zero]
    exact mul_left_inj' ha
  constructor
  · rintro ⟨b, -, hy, -, h2, -⟩
    rw [(key b).1 h2] at hy
    exact hy
  · intro hy
    exact ⟨_, pow_ne_zero _ ha, hy, by simp, (key _).2 rfl, by simp⟩

/-- Proposition (g:prop:autF), `F_3^n`: there is an automorphism with `f(e_1) = u = ∑ a_k e_k` and
`f(e_n) = y` iff `a = a_1 ≠ 0`, `a_n = 0` and `y = b_{n-1} e_{n-1} + b_n e_n` with
`b_n^2 = a^{n-1}`. -/
theorem F3.exists_aut_iff (hn : 4 ≤ n) (u y : (F3 K n).Alg) :
    (∃ f : (F3 K n).Alg ≃ₐ[K] (F3 K n).Alg, f ((F3 K n).vec 1) = u ∧ f ((F3 K n).vec n) = y) ↔
      (F3 K n).coord 1 u ≠ 0 ∧ (F3 K n).coord n u = 0 ∧
        ∃ b' b : K, b ^ 2 = (F3 K n).coord 1 u ^ (n - 1) ∧
          y = b' • (F3 K n).vec (n - 1) + b • (F3 K n).vec n := by
  refine (Fil.exists_aut_iff hn isF3 u y).trans (and_congr_right fun ha => ?_)
  constructor
  · rintro ⟨b', b, hb, hy, h1, -, h3⟩
    refine ⟨?_, b', b, ?_, hy⟩
    · rw [one_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hb
    · rw [one_mul, one_mul] at h3
      rw [pow_two]
      exact h3
  · rintro ⟨hu, b', b, hb, hy⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hb
      exact pow_ne_zero _ ha hb.symm
    refine ⟨b', b, hb0, hy, ?_, ?_, ?_⟩
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hu) _
    · rw [show (Fil K n 0 1).coord n u = 0 from hu]
      ring
    · rw [one_mul, one_mul, ← pow_two]
      exact hb

end ZinbielGradings
