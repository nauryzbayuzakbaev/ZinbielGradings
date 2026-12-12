import ZinbielGradings.Tables
import ZinbielGradings.Torus

/-!
# Null-filiform Zinbiel algebras (Section 2)

Automorphisms and the maximal torus of `NF_n` (g:prop:autNF, g:lem:NT) and the classification of
its gradings by abelian groups (g:lem:normal, g:lem:NFhom, g:thm:NF, g:ex:n5).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace NF

variable (K : Type*) [Field K] (n : ℕ)

/-- The automorphisms `t_a = diag(a, a², …, aⁿ)`, `a ≠ 0`; they form the torus `T`. -/
def torus : Subgroup ((NF K n).Alg ≃ₐ[K] (NF K n).Alg) where
  carrier := {φ | ∃ a : K, a ≠ 0 ∧ ∀ k, φ ((NF K n).vec k) = a ^ k • (NF K n).vec k}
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
    rw [show φ (φ⁻¹ ((NF K n).vec k)) = (NF K n).vec k from φ.apply_symm_apply _, map_smul, h,
      smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]

variable {K n} in
theorem vec_mem_span_deg (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (NF K n).vec k ∈ Submodule.span K
      ((NF K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) = (k : ZMod d)}) := by
  by_cases hkn : k ≤ n
  · rw [(NF K n).vec_eq_e hk hkn]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change (((k - 1 : ℕ) + 1 : ℕ) : ZMod d) = (k : ZMod d)
    rw [Nat.sub_add_cancel hk]
  · rw [(NF K n).vec_eq_zero (Or.inr (by omega))]
    exact Submodule.zero_mem _

variable {K n} in
theorem e_mul_e_mem (d : ℕ) (i j : Fin n) :
    (NF K n).e i * (NF K n).e j ∈ Submodule.span K ((NF K n).e ''
      {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) =
        (((i : ℕ) + 1 : ℕ) : ZMod d) + (((j : ℕ) + 1 : ℕ) : ZMod d)}) := by
  rw [← (NF K n).vec_succ, ← (NF K n).vec_succ, NF_mul K n (by omega) (by omega), ← Nat.cast_add]
  exact Submodule.smul_mem _ _ (vec_mem_span_deg d (by omega))

/-- The grading `Γ(d)` of (g:thm:NF): `deg e_k = k̄ ∈ ℤ_d`;
for `d = 0` this is `deg e_k = k ∈ ℤ`. -/
noncomputable def grading (d : ℕ) : Grading (NF K n).parity (ZMod d) :=
  Grading.ofBasis (NF K n).e (NF K n).par (fun i => by
      rw [Table.parity_eq_span]; exact Submodule.subset_span ⟨i, rfl, rfl⟩)
    (fun i => ((i : ℕ) + 1 : ℕ)) (e_mul_e_mem d)

/-- The partitions of the basis of `NF_5` listed in (g:ex:n5), indexed by `d`:
`Γ(0)` (B), `Γ(1)` (A) and `Γ(i)`, `i = 2, 3, 4` (C). -/
def exampleFive : Fin 5 → List (List ℕ) :=
  ![[[1], [2], [3], [4], [5]], [[1, 2, 3, 4, 5]], [[1, 3, 5], [2, 4]], [[1, 4], [2, 5], [3]],
    [[1, 5], [2], [3], [4]]]

variable {K n}

/-- `e_k = f_k(e_1)` (remark after g:def:nf). -/
theorem vec_eq_fpow [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    (NF K n).vec k = fpow K ((NF K n).vec 1) k := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change _ = ((k + 1 : ℕ) : K)⁻¹ • (fpow K _ (k + 1) * _)
    rw [← ih, NF_mul K n (by omega) le_rfl, show k + 1 + 1 - 1 = k + 1 by omega,
      Nat.choose_one_right, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]

theorem superAut_eq_top : superAut (NF K n).parity = ⊤ := by
  rw [NF_parity]
  exact superAut_trivialParity

theorem isSuperalgebra : IsSuperalgebra (NF K n).parity := by
  rw [NF_parity]
  exact isSuperalgebra_trivialParity

theorem mem_parity_zero (x : (NF K n).Alg) : x ∈ (NF K n).parity 0 := by
  rw [NF_parity]
  simp [trivialParity]

/-- The subspaces `Z_m = ⟨e_k | k ≥ m⟩`; `Z_m = (NF_n)^m` for `m ≥ 1`. -/
def Z (m : ℕ) : Submodule K (NF K n).Alg := Submodule.span K ((NF K n).vec '' Set.Ici m)

theorem vec_mem_Z {m k : ℕ} (h : m ≤ k) : (NF K n).vec k ∈ Z (K := K) (n := n) m :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem Z_anti {m m' : ℕ} (h : m ≤ m') : Z (K := K) (n := n) m' ≤ Z m :=
  Submodule.span_mono (Set.image_mono fun _ hk => le_trans h hk)

theorem mem_Z_iff {m : ℕ} (x : (NF K n).Alg) :
    x ∈ Z m ↔ ∀ k, 1 ≤ k → k ≤ n → k < m → (NF K n).coord k x = 0 := by
  rw [Z, Table.mem_span_vec_iff]
  refine ⟨fun h k hk hkn hkm => h k hk hkn (by simpa using hkm),
    fun h k hk hkn hkS => h k hk hkn (by simpa using hkS)⟩

theorem coord_eq_zero_of_mem_Z {m k : ℕ} {x : (NF K n).Alg} (hx : x ∈ Z m) (hk : k < m) :
    (NF K n).coord k x = 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · exact (mem_Z_iff x).1 hx k h.1 h.2 hk
  · simp only [Table.coord_apply, h, ↓reduceDIte]

theorem Z_one : Z (K := K) (n := n) 1 = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (NF K n).span_vec_eq_top]
  exact Submodule.span_mono (Set.image_mono fun _ hk => hk.1)

theorem Z_eq_bot {m : ℕ} (h : n < m) : Z (K := K) (n := n) m = ⊥ := by
  rw [Z, Submodule.span_eq_bot]
  rintro _ ⟨k, hk, rfl⟩
  exact (NF K n).vec_eq_zero (Or.inr (by simp only [Set.mem_Ici] at hk; omega))

theorem mul_mem_Z {a b : ℕ} {x y : (NF K n).Alg} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : x ∈ Z a)
    (hy : y ∈ Z b) : x * y ∈ Z (a + b) := by
  have : Submodule.map₂ (LinearMap.mul K _) (Z (K := K) (n := n) a) (Z b) ≤ Z (a + b) := by
    rw [Z, Z, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    simp only [Set.mem_Ici] at hi hj
    simp only [LinearMap.mul_apply', SetLike.mem_coe]
    rw [NF_mul K n (by omega) (by omega)]
    exact Submodule.smul_mem _ _ (vec_mem_Z (by omega))
  exact this (Submodule.apply_mem_map₂ _ hx hy)

theorem sub_mem_Z_three (u : (NF K n).Alg) :
    u - (NF K n).coord 1 u • (NF K n).vec 1 - (NF K n).coord 2 u • (NF K n).vec 2 ∈ Z 3 := by
  refine (mem_Z_iff _).2 fun k hk hkn hk3 => ?_
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · simp [Table.coord_vec, hkn]
  · simp [Table.coord_vec, hkn]

/-- The key computation: `f_i(u) ∈ a^i e_i + binom(i+1, 2) a^{i-1} a_2 e_{i+1} + Z_{i+2}`. -/
theorem fpow_sub_mem [CharZero K] (u : (NF K n).Alg) {i : ℕ} (hi : 1 ≤ i) :
    fpow K u i - (NF K n).coord 1 u ^ i • (NF K n).vec i -
      (((i + 1).choose 2 : K) * (NF K n).coord 1 u ^ (i - 1) * (NF K n).coord 2 u) •
        (NF K n).vec (i + 1) ∈ Z (i + 2) := by
  set a := (NF K n).coord 1 u
  set a₂ := (NF K n).coord 2 u
  set V := (NF K n).vec
  induction i, hi using Nat.le_induction with
  | base =>
    have := sub_mem_Z_three u
    simpa [fpow] using this
  | succ i hi ih =>
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    set c : K := ((m + 1 + 1).choose 2 : K) * a ^ m * a₂ with hc
    set c' : K := ((m + 1 + 1 + 1).choose 2 : K) * a ^ (m + 1) * a₂ with hc'
    set w := fpow K u (m + 1) - a ^ (m + 1) • V (m + 1) - c • V (m + 1 + 1) with hw
    have ih' : w ∈ Z (m + 1 + 2) := by simpa [hc] using ih
    set w' := u - a • V 1 - a₂ • V 2 with hw'
    have hw'Z : w' ∈ Z 3 := sub_mem_Z_three u
    have hF : fpow K u (m + 1) = a ^ (m + 1) • V (m + 1) + c • V (m + 1 + 1) + w := by
      rw [hw]; abel
    have hu : u = a • V 1 + a₂ • V 2 + w' := by rw [hw']; abel
    have h1 : V (m + 1) * V 1 = ((m + 1 : ℕ) : K) • V (m + 1 + 1) := by
      rw [NF_mul K n (by omega) le_rfl, show m + 1 + 1 - 1 = m + 1 by omega, Nat.choose_one_right]
    have h2 : V (m + 1) * V 2 = ((m + 1 + 1).choose 2 : K) • V (m + 1 + 1 + 1) := by
      rw [NF_mul K n (by omega) (by omega), show m + 1 + 2 - 1 = m + 1 + 1 by omega,
        show m + 1 + 2 = m + 1 + 1 + 1 by omega]
    have h3 : V (m + 1 + 1) * V 1 = ((m + 1 + 1 : ℕ) : K) • V (m + 1 + 1 + 1) := by
      rw [NF_mul K n (by omega) le_rfl, show m + 1 + 1 + 1 - 1 = m + 1 + 1 by omega,
        Nat.choose_one_right]
    have hA1 : (a ^ (m + 1) • V (m + 1)) * u = (a ^ (m + 1) * a * ((m + 1 : ℕ) : K)) •
        V (m + 1 + 1) + (a ^ (m + 1) * a₂ * ((m + 1 + 1).choose 2 : K)) • V (m + 1 + 1 + 1) +
        a ^ (m + 1) • (V (m + 1) * w') := by
      conv_lhs => rw [hu]
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, smul_smul]
      module
    have hA2 : (c • V (m + 1 + 1)) * u = (c * a * ((m + 1 + 1 : ℕ) : K)) • V (m + 1 + 1 + 1) +
        (c * a₂) • (V (m + 1 + 1) * V 2) + c • (V (m + 1 + 1) * w') := by
      conv_lhs => rw [hu]
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h3, smul_smul]
      module
    have hFu : fpow K u (m + 1) * u = ((m + 1 : ℕ) : K) • fpow K u (m + 1 + 1) :=
      fpow_mul_self u (by omega)
    have hm0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    set X := fpow K u (m + 1 + 1) - a ^ (m + 1 + 1) • V (m + 1 + 1) - c' • V (m + 1 + 1 + 1)
    have hcoef : a ^ (m + 1) * a₂ * ((m + 1 + 1).choose 2 : K) + c * a * ((m + 1 + 1 : ℕ) : K) =
        ((m + 1 : ℕ) : K) * c' := by
      rw [hc, hc', Nat.cast_choose_two, Nat.cast_choose_two]
      push_cast
      ring
    have hX : ((m + 1 : ℕ) : K) • X = a ^ (m + 1) • (V (m + 1) * w') +
        (c * a₂) • (V (m + 1 + 1) * V 2) + c • (V (m + 1 + 1) * w') + w * u := by
      have e1 : ((m + 1 : ℕ) : K) • X = fpow K u (m + 1) * u -
          (((m + 1 : ℕ) : K) * a ^ (m + 1 + 1)) • V (m + 1 + 1) -
          (((m + 1 : ℕ) : K) * c') • V (m + 1 + 1 + 1) := by
        simp only [X, smul_sub, hFu, smul_smul]
      rw [e1, hF, add_mul, add_mul, hA1, hA2, ← hcoef]
      module
    have hmem : ((m + 1 : ℕ) : K) • X ∈ Z (m + 1 + 1 + 2) := by
      rw [hX]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Z_anti (by omega)
          (mul_mem_Z (a := m + 1) (b := 3) (by omega) (by omega) (vec_mem_Z le_rfl) hw'Z))
      · exact Submodule.smul_mem _ _
          (mul_mem_Z (a := m + 1 + 1) (b := 2) (by omega) (by omega) (vec_mem_Z le_rfl)
            (vec_mem_Z le_rfl))
      · exact Submodule.smul_mem _ _ (Z_anti (by omega)
          (mul_mem_Z (a := m + 1 + 1) (b := 3) (by omega) (by omega) (vec_mem_Z le_rfl) hw'Z))
      · exact Z_anti (by omega)
          (mul_mem_Z (a := m + 1 + 2) (b := 1) (by omega) le_rfl ih' (by rw [Z_one]; trivial))
    have := Submodule.smul_mem _ ((m + 1 : ℕ) : K)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this

/-- (g:eq:fkNF): `f_k(u) = 0` for `k > n`. -/
theorem fpow_eq_zero [CharZero K] (u : (NF K n).Alg) {k : ℕ} (hk : n < k) : fpow K u k = 0 := by
  have h := fpow_sub_mem u (by omega : 1 ≤ k)
  rw [Z_eq_bot (by omega), Submodule.mem_bot, (NF K n).vec_eq_zero (Or.inr hk),
    (NF K n).vec_eq_zero (Or.inr (by omega)), smul_zero, smul_zero, sub_zero, sub_zero] at h
  exact h

/-- For `c_1(u) ≠ 0` the map `e_k ↦ f_k(u)` is an automorphism (proof of g:lem:normal and of
the converse in g:prop:autNF). -/
theorem exists_aut_fpow [CharZero K] (u : (NF K n).Alg) (hu : (NF K n).coord 1 u ≠ 0) :
    ∃ φ ∈ superAut (NF K n).parity, ∀ k, 1 ≤ k → k ≤ n → φ ((NF K n).vec k) = fpow K u k := by
  set a := (NF K n).coord 1 u
  let b : Fin n → (NF K n).Alg := fun i => fpow K u ((i : ℕ) + 1)
  set S := Submodule.span K (Set.range b)
  have hb : ∀ k, 1 ≤ k → k ≤ n → fpow K u k ∈ S := fun k hk hkn =>
    Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp only [b]; congr 1; omega⟩
  have hV : ∀ k, 1 ≤ k → k ≤ n → (NF K n).vec k ∈ S := by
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
      · rw [show (NF K n).vec j = 0 from (NF K n).vec_eq_zero (Or.inr (by omega))]
        exact Submodule.zero_mem _
    set c : K := ((k + 1).choose 2 : K) * a ^ (k - 1) * (NF K n).coord 2 u
    set w := fpow K u k - a ^ k • (NF K n).vec k - c • (NF K n).vec (k + 1) with hw
    have h : w ∈ Z (k + 2) := fpow_sub_mem u hk
    have hak : a ^ k ≠ 0 := pow_ne_zero _ hu
    have e : (NF K n).vec k = (a ^ k)⁻¹ • (fpow K u k - w - c • (NF K n).vec (k + 1)) := by
      rw [hw, show fpow K u k - (fpow K u k - a ^ k • (NF K n).vec k -
          c • (NF K n).vec (k + 1)) - c • (NF K n).vec (k + 1) = a ^ k • (NF K n).vec k by abel,
        inv_smul_smul₀ hak]
    rw [e]
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem (hb k hk hkn) (hZ (Z_anti (by omega) h)))
      (Submodule.smul_mem _ _ (hZ (vec_mem_Z le_rfl))))
  have hspan : ⊤ ≤ S := by
    rw [← (NF K n).span_vec_eq_top, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hV k hk.1 hk.2
  have hcard : Fintype.card (Fin n) = finrank K (NF K n).Alg := by
    rw [finrank_eq_card_basis (NF K n).e]
  let e' := basisOfTopLeSpanOfCardEqFinrank b hspan hcard
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  have hrepr : ∀ k, 1 ≤ k → e'.repr (fpow K u k) = (NF K n).e.repr ((NF K n).vec k) := by
    intro k hk
    by_cases hkn : k ≤ n
    · rw [(NF K n).vec_eq_e hk hkn, show fpow K u k = e' ⟨k - 1, by omega⟩ by
        rw [he']; simp only [b]; congr 1; omega, Basis.repr_self, Basis.repr_self]
    · rw [fpow_eq_zero u (by omega), (NF K n).vec_eq_zero (Or.inr (by omega)), map_zero,
        map_zero]
  have hmul : ∀ i j k, e'.repr (e' i * e' j) k =
      (NF K n).e.repr ((NF K n).e i * (NF K n).e j) k := by
    intro i j k
    rw [he', he', ← (NF K n).vec_succ, ← (NF K n).vec_succ]
    simp only [b]
    rw [fpow_mul_fpow (NF_isZinbiel K n) u (by omega) (by omega),
      NF_mul K n (by omega) (by omega), map_smul, map_smul, hrepr _ (by omega)]
  obtain ⟨φ, hφ, hφe⟩ := exists_aut_of_same_table isSuperalgebra (NF K n).e e' hmul (fun _ => 0)
    (fun _ => mem_parity_zero _) (fun _ => mem_parity_zero _)
  refine ⟨φ, hφ, fun k hk hkn => ?_⟩
  rw [(NF K n).vec_eq_e hk hkn, hφe, he']
  simp only [b]
  congr 1
  omega

/-- Proposition (g:prop:autNF): for `f ∈ Aut(NF_n)`, `a = a_1 = c_1(f(e_1)) ≠ 0`. -/
theorem aut_coord_one_ne_zero (hn : 1 ≤ n) (f : (NF K n).Alg ≃ₐ[K] (NF K n).Alg) :
    (NF K n).coord 1 (f ((NF K n).vec 1)) ≠ 0 := by
  intro h0
  set V := (NF K n).vec
  have h1 : f (V 1) ∈ Z 2 := (mem_Z_iff _).2 fun k hk hkn hk2 => by
    obtain rfl : k = 1 := by omega
    exact h0
  have hall : ∀ k, 1 ≤ k → f (V k) ∈ Z 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h1
    | succ k hk _ =>
      have : V (k + 1) = V 1 * V k := by
        rw [NF_mul K n le_rfl hk, show 1 + k - 1 = k by omega, Nat.choose_self, Nat.cast_one,
          one_smul, add_comm]
      rw [this, map_mul]
      exact Z_anti (by omega) (mul_mem_Z (b := 1) (by omega) le_rfl h1 (by rw [Z_one]; trivial))
  have hx : f.symm (V 1) ∈ Submodule.span K (V '' Set.Icc 1 n) := by
    rw [(NF K n).span_vec_eq_top]; trivial
  have hmap := Submodule.mem_map_of_mem (f := (f : (NF K n).Alg →ₗ[K] (NF K n).Alg)) hx
  rw [Submodule.map_span] at hmap
  have hle : Submodule.span K ((f : (NF K n).Alg →ₗ[K] (NF K n).Alg) '' (V '' Set.Icc 1 n)) ≤
      Z 2 := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact hall k hk.1
  have h2 := hle hmap
  simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] at h2
  have := coord_eq_zero_of_mem_Z h2 (by omega : 1 < 2)
  simp [V, Table.coord_vec, hn] at this

/-- Proposition (g:prop:autNF): `f(e_i) = f_i(∑ a_j e_j)` for `1 ≤ i ≤ n`. -/
theorem aut_apply_vec [CharZero K] (f : (NF K n).Alg ≃ₐ[K] (NF K n).Alg) {i : ℕ} (hi : 1 ≤ i)
    (_hin : i ≤ n) : f ((NF K n).vec i) = fpow K (f ((NF K n).vec 1)) i := by
  rw [vec_eq_fpow hi, map_fpow]

/-- Proposition (g:prop:autNF): for `u = ∑ a_j e_j`,
`f_i(u) = a^i e_i + binom(i+1, 2) a^{i-1} a_2 e_{i+1} + (terms in e_{i+2}, …, e_n)`. -/
theorem coord_fpow [CharZero K] (u : (NF K n).Alg) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (∀ k < i, (NF K n).coord k (fpow K u i) = 0) ∧
    (NF K n).coord i (fpow K u i) = (NF K n).coord 1 u ^ i ∧
    (i + 1 ≤ n → (NF K n).coord (i + 1) (fpow K u i) =
      ((i + 1).choose 2 : K) * (NF K n).coord 1 u ^ (i - 1) * (NF K n).coord 2 u) := by
  set a := (NF K n).coord 1 u
  set c : K := ((i + 1).choose 2 : K) * a ^ (i - 1) * (NF K n).coord 2 u
  have h := fpow_sub_mem u hi
  set w := fpow K u i - a ^ i • (NF K n).vec i - c • (NF K n).vec (i + 1)
  have hF : fpow K u i = a ^ i • (NF K n).vec i + c • (NF K n).vec (i + 1) + w := by
    simp only [w]; abel
  have hc : ∀ k, (NF K n).coord k (fpow K u i) = a ^ i * (NF K n).coord k ((NF K n).vec i) +
      c * (NF K n).coord k ((NF K n).vec (i + 1)) + (NF K n).coord k w := fun k => by
    rw [hF, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨fun k hk => ?_, ?_, fun hin' => ?_⟩
  · rw [hc, coord_eq_zero_of_mem_Z h (by omega), Table.coord_vec, Table.coord_vec,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · rw [hc, coord_eq_zero_of_mem_Z h (by omega), Table.coord_vec, Table.coord_vec,
      ite_eq_left ⟨hi, hin, rfl⟩, ite_eq_right (by omega)]
    ring
  · rw [hc, coord_eq_zero_of_mem_Z h (by omega), Table.coord_vec, Table.coord_vec,
      ite_eq_right (by omega), ite_eq_left ⟨by omega, hin', rfl⟩]
    ring

/-- Proposition (g:prop:autNF), converse: for all `a ≠ 0` and `a_2, …, a_n` there is an
automorphism with `f(e_1) = ∑ a_j e_j` (and then `f(e_i) = f_i(f(e_1))`). -/
theorem exists_aut [CharZero K] (u : (NF K n).Alg) (hu : (NF K n).coord 1 u ≠ 0) :
    ∃ f : (NF K n).Alg ≃ₐ[K] (NF K n).Alg, f ((NF K n).vec 1) = u := by
  have hn : 1 ≤ n := by
    by_contra h
    exact hu (by simp only [Table.coord_apply]; rw [dite_eq_right (by omega)])
  obtain ⟨φ, -, hφ⟩ := exists_aut_fpow u hu
  exact ⟨φ, hφ 1 le_rfl hn⟩

theorem gamma_ne_zero (i j k : Fin n) (h : (NF K n).γ i j k ≠ 0) :
    (k : ℕ) + 1 = ((i : ℕ) + 1) + ((j : ℕ) + 1) := by
  simp only [NF, Table.ofNat, chainCoeff] at h
  split_ifs at h with h'
  · exact h'.1.symm
  · exact absurd rfl h

/-- The automorphism `t_a = diag(a, a², …, aⁿ)`. -/
noncomputable def t (a : Kˣ) : (NF K n).Alg ≃ₐ[K] (NF K n).Alg :=
  (NF K n).diagAut (fun i => (i : ℕ) + 1) a gamma_ne_zero

theorem t_vec (a : Kˣ) (k : ℕ) : t a ((NF K n).vec k) = (a : K) ^ k • (NF K n).vec k := by
  funext i
  rw [t, Table.diagAut_apply, Table.smul_apply]
  simp only [Table.vec]
  split_ifs with h
  · rw [h]
  · simp

theorem t_mem (a : Kˣ) : t a ∈ torus K n := ⟨a, a.ne_zero, t_vec a⟩

theorem coord_t (a : Kˣ) (k : ℕ) (x : (NF K n).Alg) :
    (NF K n).coord k (t a x) = (a : K) ^ k * (NF K n).coord k x := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simp only [Table.coord_apply, h, and_self, ↓reduceDIte, t, Table.diagAut_apply]
    rw [Nat.sub_add_cancel h.1]
  · simp only [Table.coord_apply, h, ↓reduceDIte, mul_zero]

theorem eq_t_of_mem {φ : (NF K n).Alg ≃ₐ[K] (NF K n).Alg} (hφ : φ ∈ torus K n) :
    ∃ a : Kˣ, φ = t a := by
  obtain ⟨a, ha, h⟩ := hφ
  refine ⟨Units.mk0 a ha, AlgEquiv.toLinearMap_injective ((NF K n).e.ext fun i => ?_)⟩
  rw [← (NF K n).vec_succ]
  simp only [AlgEquiv.toLinearMap_apply, h, t_vec, Units.val_mk0]

/-- The diagonal automorphisms `t_a` form a torus (after g:prop:autNF). -/
theorem isTorus : IsTorus (NF K n).parity (torus K n) := by
  refine ⟨by rw [superAut_eq_top]; exact le_top, 1, n, (NF K n).e, fun i _ => (i : ℤ) + 1,
    fun z => ⟨t (z 0), t_mem _, fun i => ?_⟩, fun φ hφ => ?_⟩
  · rw [← (NF K n).vec_succ, t_vec]
    simp only [Fin.prod_univ_one]
    rw [show (i : ℤ) + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
  · obtain ⟨a, ha, h⟩ := hφ
    refine ⟨fun _ => Units.mk0 a ha, fun i => ?_⟩
    rw [← (NF K n).vec_succ, h]
    simp only [Fin.prod_univ_one]
    rw [show (i : ℤ) + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_mk0]

/-- Lemma (g:lem:NT): `N(T) = T`. -/
theorem normalizer_torus [CharZero K] :
    Subgroup.normalizer (torus K n : Set ((NF K n).Alg ≃ₐ[K] (NF K n).Alg)) = torus K n := by
  refine le_antisymm (fun M hM => ?_) Subgroup.le_normalizer
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_ne_zero, fun k => ?_⟩
    rw [(NF K 0).vec_eq_zero (by omega), map_zero, smul_zero]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨b, hb⟩ := eq_t_of_mem
    ((Subgroup.mem_normalizer_iff.1 hM (t (Units.mk0 2 h2))).1 (t_mem _))
  set u := M ((NF K n).vec 1) with hu_def
  have hu : t b u = (2 : K) • u := by
    rw [← hb, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hu_def,
      show M⁻¹ (M ((NF K n).vec 1)) = (NF K n).vec 1 from M.symm_apply_apply _, t_vec, map_smul]
    simp
  have hc : ∀ k, (b : K) ^ k * (NF K n).coord k u = 2 * (NF K n).coord k u := fun k => by
    rw [← coord_t, hu, map_smul, smul_eq_mul]
  set a := (NF K n).coord 1 u
  have ha : a ≠ 0 := aut_coord_one_ne_zero hn M
  have hb2 : (b : K) = 2 := by
    have := hc 1
    rw [pow_one] at this
    exact mul_right_cancel₀ ha this
  have hu' : u = a • (NF K n).vec 1 := by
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
  · rw [aut_apply_vec M h.1 h.2, ← hu_def, hu', fpow_smul, ← vec_eq_fpow h.1]
  · rw [(NF K n).vec_eq_zero (by omega), map_zero, smul_zero]

/-- `T` is a maximal torus (after g:prop:autNF; follows from g:lem:NT). -/
theorem isMaximalTorus [CharZero K] : IsMaximalTorus (NF K n).parity (torus K n) := by
  refine ⟨isTorus, fun S hS hTS => le_antisymm (fun s hs => ?_) hTS⟩
  rw [← normalizer_torus]
  refine Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [hS.commute hs (hTS hh), mul_inv_cancel_right]
    exact hh
  · have e : h = s⁻¹ * (s * h * s⁻¹) * s := by group
    rw [e, hS.commute (inv_mem hs) (hTS hh), inv_mul_cancel_right]
    exact hh

/-- Lemma (g:lem:normal): for every grading `Γ` there are `φ ∈ Aut(NF_n)` and `x ∈ G` with
`φ(e_k) ∈ A_{kx}`; hence `Γ` is equivalent, even isomorphic, to the diagonal grading `φ⁻¹(Γ)`
with `deg e_k = kx`. -/
theorem exists_normal_form [CharZero K] {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF K n).parity G) :
    ∃ (φ : (NF K n).Alg ≃ₐ[K] (NF K n).Alg) (hφ : φ ∈ superAut (NF K n).parity) (x : G),
      (∀ k, 1 ≤ k → k ≤ n → φ ((NF K n).vec k) ∈ Γ.comp (k • x)) ∧
      Γ.Equivalent (Γ.pullback φ hφ) ∧ Γ.Isomorphic (Γ.pullback φ hφ) ∧
      ∀ k, 1 ≤ k → k ≤ n → (NF K n).vec k ∈ (Γ.pullback φ hφ).comp (k • x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_mem _, 0, fun k hk hkn => by omega, Γ.equivalent_pullback 1 (one_mem _),
      Γ.isomorphic_pullback 1 (one_mem _), fun k hk hkn => by omega⟩
  have hc1 : (NF K n).coord 1 ((NF K n).vec 1) ≠ 0 := by
    rw [Table.coord_vec, ite_eq_left ⟨le_rfl, hn, rfl⟩]
    exact one_ne_zero
  obtain ⟨g, -, hg⟩ := Γ.isGrading.exists_component_ne_zero Γ.isGrading.isGradedSubspace_top
    ((NF K n).coord 1) Submodule.mem_top hc1
  obtain ⟨φ, hφ, hφv⟩ := exists_aut_fpow _ hg
  have hmem : ∀ k, 1 ≤ k → k ≤ n → φ ((NF K n).vec k) ∈ Γ.comp (k • g) := fun k hk hkn => by
    rw [hφv k hk hkn]
    exact fpow_mem Γ (Γ.isGrading.component_mem g _) hk
  exact ⟨φ, hφ, g, hmem, Γ.equivalent_pullback φ hφ, Γ.isomorphic_pullback φ hφ, hmem⟩

theorem grading_comp (d : ℕ) (g : ZMod d) : (grading K n d).comp g =
    Submodule.span K ((NF K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ZMod d) = g}) := rfl

theorem e_mem_grading (d : ℕ) (i : Fin n) :
    (NF K n).e i ∈ (grading K n d).comp (((i : ℕ) + 1 : ℕ) : ZMod d) := by
  rw [grading_comp]
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

theorem support_grading (d : ℕ) :
    (grading K n d).support = Set.range fun l : Fin n => (((l : ℕ) + 1 : ℕ) : ZMod d) := by
  ext g
  exact (grading K n d).mem_support_iff (NF K n).e _ (e_mem_grading d) g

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

/-- In `Γ(d)`, `deg e_k = k̄` (g:thm:NF). -/
theorem vec_mem_grading (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (NF K n).vec k ∈ (grading K n d).comp (k : ZMod d) := by
  rw [(NF K n).vec_eq_e hk hkn]
  have := e_mem_grading (K := K) (n := n) d ⟨k - 1, by omega⟩
  simp only [Nat.sub_add_cancel hk] at this
  exact this

/-- Lemma (g:lem:NFhom): if `e_1` is homogeneous, the grading is equivalent to one of the gradings
`Γ(d)`, `0 ≤ d ≤ n - 1`, of (g:thm:NF). -/
theorem equivalent_of_homogeneous [CharZero K] (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF K n).parity G) {x : G} (hx : (NF K n).vec 1 ∈ Γ.comp x) :
    ∃ d : Fin n, Γ.Equivalent (grading K n d) := by
  have hv : ∀ k, 1 ≤ k → (NF K n).vec k ∈ Γ.comp (k • x) := fun k hk => by
    rw [vec_eq_fpow hk]
    exact fpow_mem Γ hx hk
  set o := addOrderOf x
  let d : ℕ := if 1 ≤ o ∧ o < n then o else 0
  have hd : d < n := by simp only [d]; split_ifs <;> omega
  refine ⟨⟨d, hd⟩, ?_⟩
  have hdiag : ∀ φ ∈ superAut (NF K n).parity, ∀ i : Fin n,
      (NF K n).e.repr (φ ((NF K n).e i)) i ≠ 0 := by
    intro φ _ i
    rw [Table.repr_e, ← (NF K n).vec_succ, aut_apply_vec φ (by omega) (by omega),
      (coord_fpow _ (by omega) (by omega)).2.1]
    exact pow_ne_zero _ (aut_coord_one_ne_zero hn φ)
  have hΓ : ∀ i : Fin n, (NF K n).e i ∈ Γ.comp (((i : ℕ) + 1) • x) := fun i => by
    rw [← (NF K n).vec_succ]
    exact hv _ (by omega)
  refine (Grading.equivalent_iff_same_partition (NF K n).e hdiag Γ (grading K n d)
    (fun i => ⟨_, hΓ i⟩) (fun i => ⟨_, e_mem_grading d i⟩)).2 fun i j => ?_
  rw [Γ.sameComponent_iff (NF K n).e _ hΓ, (grading K n d).sameComponent_iff (NF K n).e _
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

/-- Theorem (g:thm:NF): every grading of `NF_n` by an abelian group is equivalent to exactly one
of the `n` gradings `Γ(0), …, Γ(n-1)`. -/
theorem gradings_classification [CharZero K] (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF K n).parity G) : ∃! d : Fin n, Γ.Equivalent (grading K n d) := by
  obtain ⟨φ, hφ, x, -, hequiv, -, hdiagv⟩ := exists_normal_form Γ
  obtain ⟨d, hd⟩ := equivalent_of_homogeneous hn (Γ.pullback φ hφ) (by
    simpa using hdiagv 1 le_rfl hn)
  refine ⟨d, hequiv.trans hd, fun d' hd' => ?_⟩
  obtain ⟨-, -, σ, -⟩ := hd'.symm.trans (hequiv.trans hd)
  have h := Nat.card_congr σ
  rw [card_support_grading, card_support_grading] at h
  have := d.isLt
  have := d'.isLt
  exact Fin.ext (by split_ifs at h <;> omega)

/-- Theorem (g:thm:NF), A: `Γ(1)` is the trivial grading. -/
theorem grading_one : (grading K n 1).comp 0 = ⊤ := by
  rw [grading_comp, eq_top_iff, ← (NF K n).e.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨l, rfl⟩
  exact ⟨l, Subsingleton.elim _ _, rfl⟩

/-- Theorem (g:thm:NF), B: `Γ(0)` is the `ℤ`-grading `⟨e_1⟩_1 ⊕ ⋯ ⊕ ⟨e_n⟩_n`. -/
theorem grading_zero_comp {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (grading K n 0).comp (k : ℤ) = Submodule.span K {(NF K n).vec k} := by
  change Submodule.span K ((NF K n).e '' {l : Fin n | (((l : ℕ) + 1 : ℕ) : ℤ) = (k : ℤ)}) = _
  rw [(NF K n).vec_eq_e hk hkn, ← Set.image_singleton]
  congr 2
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- The classes (g:eq:classes): `r + t i ≤ n` iff `t ≤ m_r`. -/
theorem classes_le_iff {i r t : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hri : r ≤ i) (hin : i ≤ n - 1) :
    r + t * i ≤ n ↔ t ≤ if r ≤ n % i then n / i else n / i - 1 := by
  have h1 := Nat.div_add_mod n i
  have h2 := Nat.mod_lt n (by omega : i > 0)
  have hq : 1 ≤ n / i := Nat.div_pos (by omega) (by omega)
  rw [mul_comm] at h1
  split_ifs with hrp
  · constructor
    · intro h
      by_contra ht
      have := Nat.mul_le_mul_right i (show n / i + 1 ≤ t by omega)
      rw [add_one_mul] at this
      omega
    · intro ht
      have := Nat.mul_le_mul_right i ht
      omega
  · constructor
    · intro h
      by_contra ht
      have := Nat.mul_le_mul_right i (show n / i ≤ t by omega)
      omega
    · intro ht
      have := Nat.mul_le_mul_right i ht
      rw [Nat.sub_one_mul] at this
      have : i ≤ n / i * i := Nat.le_mul_of_pos_left i (by omega)
      omega

/-- Theorem (g:thm:NF), C: for `2 ≤ i ≤ n - 1` and `1 ≤ r ≤ i`,
`A_{r̄} = ⟨e_r, e_{r+i}, …, e_{r+m_r i}⟩`, where `n = m i + p`, `0 ≤ p ≤ i - 1`, and `m_r = m` for
`r ≤ p`, `m_r = m - 1` for `r > p`. -/
theorem grading_comp_of_two_le {i r : ℕ} (hi : 2 ≤ i) (hin : i ≤ n - 1) (hr : 1 ≤ r)
    (hri : r ≤ i) :
    (grading K n i).comp (r : ZMod i) = Submodule.span K
      ((fun t => (NF K n).vec (r + t * i)) ''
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
      refine ⟨c, (classes_le_iff (by omega) hr hri hin).1 ?_, ?_⟩
      · rw [mul_comm] at hc
        omega
      · rw [mul_comm] at hc
        omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by omega, (classes_le_iff (by omega) hr hri hin).2 ht, ?_⟩
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨t, ht, hk⟩ := (key ((l : ℕ) + 1)).1 ⟨by omega, l.isLt, hl⟩
    exact Submodule.subset_span ⟨t, ht, by simp only; rw [hk]; exact (NF K n).vec_succ l⟩
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (key (r + t * i)).2 ⟨t, ht, rfl⟩
    simp only
    rw [(NF K n).vec_eq_e h1 h2]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change (((r + t * i - 1 : ℕ) + 1 : ℕ) : ZMod i) = r
    rw [Nat.sub_add_cancel h1]
    exact h3

/-- Theorem (g:thm:NF): all the gradings `Γ(d)` are toral. -/
theorem grading_isToral [CharZero K] [IsAlgClosed K] (d : Fin n) : (grading K n d).IsToral := by
  obtain ⟨d, hd⟩ := d
  change (grading K n d).IsToral
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Kˣ, ∀ a b : ℕ, (ζ : K) ^ a = (ζ : K) ^ b ↔ (a : ZMod d) = b := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · refine ⟨Units.mk0 2 two_ne_zero, fun a b => ?_⟩
      rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff, Units.val_mk0]
      constructor
      · intro h
        have h' : ((2 ^ a : ℕ) : K) = ((2 ^ b : ℕ) : K) := by push_cast; exact h
        exact Nat.pow_right_injective le_rfl (Nat.cast_injective h')
      · rintro rfl
        rfl
    · have : NeZero ((d : ℕ) : K) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K d
      have hz0 : z ≠ 0 := hz.ne_zero (by omega)
      refine ⟨Units.mk0 z hz0, fun a b => ?_⟩
      have hu : IsPrimitiveRoot (Units.mk0 z hz0) d :=
        IsPrimitiveRoot.coe_units_iff.1 (by simpa using hz)
      rw [ZMod.natCast_eq_natCast_iff, hu.eq_orderOf, ← pow_eq_pow_iff_modEq,
        ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj]
  refine ⟨torus K n, isTorus, {t ζ}, Set.singleton_subset_iff.2 (t_mem ζ), fun g hg => ?_⟩
  rw [support_grading] at hg
  obtain ⟨l, rfl⟩ := hg
  refine ⟨fun _ => (ζ : K) ^ ((l : ℕ) + 1), fun v => ?_⟩
  have hr : ∀ m, (NF K n).e.repr v m = v m := fun m =>
    Pi.basisFun_repr (R := K) (η := Fin n) v m
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [grading_comp, (NF K n).e.mem_span_image]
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

/-- All gradings of `NF_n` are toral (remark after g:lem:NT). -/
theorem isToral [CharZero K] [IsAlgClosed K] (hn : 1 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (NF K n).parity G) : Γ.IsToral := by
  obtain ⟨d, hd, -⟩ := gradings_classification hn Γ
  exact Grading.IsToral.of_equivalent hd (grading_isToral d)

/-- Example (g:ex:n5): the gradings `Γ(0), …, Γ(4)` of `NF_5` split the basis as listed. -/
theorem example_five (d : Fin 5) {i j : ℕ} (hi : 1 ≤ i) (hi5 : i ≤ 5) (hj : 1 ≤ j) (hj5 : j ≤ 5) :
    (grading K 5 d).SameComponent ((NF K 5).vec i) ((NF K 5).vec j) ↔
      ∃ B ∈ exampleFive d, i ∈ B ∧ j ∈ B := by
  rw [(NF K 5).vec_eq_e hi hi5, (NF K 5).vec_eq_e hj hj5,
    (grading K 5 d).sameComponent_iff (NF K 5).e _ (e_mem_grading d)]
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  rw [ZMod.natCast_eq_natCast_iff]
  fin_cases d <;> interval_cases i <;> interval_cases j <;> decide

end NF

end ZinbielGradings
