import ZinbielGradings.Filiform.Aut
import ZinbielGradings.Torus

/-!
# Diagonal automorphisms and tori of the filiform Zinbiel algebras (Section 3)

The operators `t_{a,b} = diag(a, a², …, a^{n-1}; b)`, the groups `D` of diagonal automorphisms, the
maximal tori `T` (the table after g:prop:autF) and the normalizers `N(T)` (g:lem:NTfil).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace Fil

variable {K : Type*} [Field K] {n : ℕ} {β γ : K}

local notation "T" => Fil K n β γ

/-- `φ = t_{a,b} = diag(a, a², …, a^{n-1}; b)`; the last entry is the eigenvalue on `e_n`. -/
def IsDiag (φ : (T).Alg ≃ₐ[K] (T).Alg) (a b : K) : Prop :=
  (∀ k, 1 ≤ k → k < n → φ ((T).vec k) = a ^ k • (T).vec k) ∧ φ ((T).vec n) = b • (T).vec n

variable (K n β γ) in
/-- The group `D` of diagonal automorphisms. -/
def D : Subgroup ((T).Alg ≃ₐ[K] (T).Alg) where
  carrier := {φ | ∀ k, 1 ≤ k → k ≤ n → ∃ c : K, φ ((T).vec k) = c • (T).vec k}
  mul_mem' := by
    intro φ ψ h h' k hk hkn
    obtain ⟨c, hc⟩ := h k hk hkn
    obtain ⟨c', hc'⟩ := h' k hk hkn
    exact ⟨c' * c, by rw [AlgEquiv.mul_apply, hc', map_smul, hc, smul_smul]⟩
  one_mem' := fun k _ _ => ⟨1, by simp⟩
  inv_mem' := by
    intro φ h k hk hkn
    obtain ⟨c, hc⟩ := h k hk hkn
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, map_eq_zero_iff φ φ.injective] at hc
      exact vec_ne_zero hk hkn hc
    refine ⟨c⁻¹, φ.injective ?_⟩
    rw [show φ (φ⁻¹ ((T).vec k)) = (T).vec k from φ.apply_symm_apply _, map_smul, hc, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]

theorem IsDiag.mul {φ ψ : (T).Alg ≃ₐ[K] (T).Alg} {a b a' b' : K} (h : IsDiag φ a b)
    (h' : IsDiag ψ a' b') : IsDiag (φ * ψ) (a * a') (b * b') := by
  refine ⟨fun k hk hkn => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, h'.1 k hk hkn, map_smul, h.1 k hk hkn, smul_smul]
    congr 1
    ring
  · rw [AlgEquiv.mul_apply, h'.2, map_smul, h.2, smul_smul, mul_comm]

theorem IsDiag.inv {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsDiag φ a b) : IsDiag φ⁻¹ a⁻¹ b⁻¹ := by
  refine ⟨fun k hk hkn => φ.injective ?_, φ.injective ?_⟩
  · rw [show φ (φ⁻¹ ((T).vec k)) = (T).vec k from φ.apply_symm_apply _, map_smul, h.1 k hk hkn,
      smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]
  · rw [show φ (φ⁻¹ ((T).vec n)) = (T).vec n from φ.apply_symm_apply _, map_smul, h.2,
      smul_smul, inv_mul_cancel₀ hb, one_smul]

variable (n β γ) in
/-- The group of the automorphisms `t_{a,b}` with `(a, b) ∈ R`. -/
def diagSub (R : Subgroup (Kˣ × Kˣ)) : Subgroup ((T).Alg ≃ₐ[K] (T).Alg) where
  carrier := {φ | ∃ p ∈ R, IsDiag φ (p.1 : K) (p.2 : K)}
  mul_mem' := by
    rintro φ ψ ⟨p, hp, h⟩ ⟨q, hq, h'⟩
    exact ⟨p * q, mul_mem hp hq, by simpa using h.mul h'⟩
  one_mem' := ⟨1, one_mem _, fun k _ _ => by simp, by simp⟩
  inv_mem' := by
    rintro φ ⟨p, hp, h⟩
    exact ⟨p⁻¹, inv_mem hp, by simpa using h.inv p.1.ne_zero p.2.ne_zero⟩

theorem mem_diagSub_iff {R : Subgroup (Kˣ × Kˣ)} {φ : (T).Alg ≃ₐ[K] (T).Alg} :
    φ ∈ diagSub n β γ R ↔ ∃ p ∈ R, IsDiag φ (p.1 : K) (p.2 : K) := Iff.rfl

/-- The eigenvalue of `t_{a,b}` on `e_k`. -/
def eig (n : ℕ) (a b : K) (k : ℕ) : K := if k = n then b else a ^ k

theorem IsDiag.apply_vec {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : K} (h : IsDiag φ a b) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : φ ((T).vec k) = eig n a b k • (T).vec k := by
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [eig, ite_eq_right hkn.ne]
    exact h.1 k hk hkn
  · rw [eig, ite_eq_left rfl]
    exact h.2

theorem IsDiag.mem_D {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : K} (h : IsDiag φ a b) :
    φ ∈ D K n β γ := fun _ hk hkn => ⟨_, h.apply_vec hk hkn⟩

theorem IsDiag.coord {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : K} (h : IsDiag φ a b) (x : (T).Alg)
    (k : ℕ) : (T).coord k (φ x) = eig n a b k * (T).coord k x := by
  have : (T).coord k ∘ₗ φ.toLinearMap = eig n a b k • (T).coord k := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h.apply_vec hj hjn, map_smul,
      LinearMap.smul_apply, Table.coord_vec]
    by_cases hkj : k = j
    · rw [hkj]
    · rw [ite_eq_right (by omega), smul_zero, smul_zero]
  exact LinearMap.congr_fun this x

theorem IsDiag.unique (hn : 4 ≤ n) {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b a' b' : K}
    (h : IsDiag φ a b) (h' : IsDiag φ a' b') : a = a' ∧ b = b' := by
  constructor
  · have := smul_left_injective K (vec_ne_zero le_rfl (by omega))
      ((h.1 1 le_rfl (by omega)).symm.trans (h'.1 1 le_rfl (by omega)))
    simpa using this
  · exact smul_left_injective K (vec_ne_zero (by omega) le_rfl) (h.2.symm.trans h'.2)

theorem D_comm {φ ψ : (T).Alg ≃ₐ[K] (T).Alg} (h : φ ∈ D K n β γ) (h' : ψ ∈ D K n β γ) :
    φ * ψ = ψ * φ := by
  refine AlgEquiv.toLinearMap_injective (Table.hom_ext fun k hk hkn => ?_)
  obtain ⟨c, hc⟩ := h k hk hkn
  obtain ⟨c', hc'⟩ := h' k hk hkn
  simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.mul_apply, hc, hc', map_smul, smul_smul, mul_comm]

/-- `D` normalizes every subgroup of `D`. -/
theorem D_le_normalizer {S : Subgroup ((T).Alg ≃ₐ[K] (T).Alg)} (hS : S ≤ D K n β γ) :
    D K n β γ ≤ Subgroup.normalizer (S : Set ((T).Alg ≃ₐ[K] (T).Alg)) := by
  intro s hs
  refine Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [D_comm hs (hS hh), mul_inv_cancel_right]
    exact hh
  · have e : h = s⁻¹ * (s * h * s⁻¹) * s := by group
    rw [e, D_comm (inv_mem hs) (hS hh), inv_mul_cancel_right]
    exact hh

/-- The conditions on the eigenvalues `a`, `b` under which `t_{a,b}` is an automorphism. -/
def EigRel (n : ℕ) (β γ a b : K) : Prop :=
  b * (β * a) = β * a ^ (n - 1) ∧ γ * b * b = γ * a ^ (n - 1)

theorem exists_isDiag [CharZero K] (hn : 4 ≤ n) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : EigRel n β γ a b) : ∃ φ : (T).Alg ≃ₐ[K] (T).Alg, IsDiag φ a b := by
  have h1 : (T).coord 1 (a • (T).vec 1) = a := by
    rw [map_smul, Table.coord_vec, ite_eq_left ⟨le_rfl, by omega, rfl⟩, smul_eq_mul, mul_one]
  have hn' : (T).coord n (a • (T).vec 1) = 0 := by
    rw [map_smul, Table.coord_vec, ite_eq_right (by omega), smul_zero]
  have h2 : (T).coord n (b • (T).vec n) = b := by
    rw [map_smul, Table.coord_vec, ite_eq_left ⟨by omega, le_rfl, rfl⟩, smul_eq_mul, mul_one]
  obtain ⟨φ, -, hφ, hφn⟩ := exists_aut (β := β) (γ := γ) hn (u := a • (T).vec 1)
    (y := b • (T).vec n) (by rwa [h1]) (Submodule.smul_mem _ _ last_mem_W) (by rwa [h2])
    (by rw [hn', mul_zero, zero_mul]) (by rw [h1, h2, hn', mul_zero, add_zero]; exact h.1)
    (by rw [h1, h2]; exact h.2)
  refine ⟨φ, fun k hk hkn => ?_, hφn⟩
  rw [hφ k hk hkn, fpow_smul, ← vec_eq_fpow hn hk hkn]

theorem isDiag_of_apply [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) {φ : (T).Alg ≃ₐ[K] (T).Alg}
    {a b : K} (h1 : φ ((T).vec 1) = a • (T).vec 1) (h2 : φ ((T).vec n) = b • (T).vec n) :
    a ≠ 0 ∧ b ≠ 0 ∧ EigRel n β γ a b ∧ IsDiag φ a b := by
  have e1 : (T).coord 1 (φ ((T).vec 1)) = a := by
    rw [h1, map_smul, Table.coord_vec, ite_eq_left ⟨le_rfl, by omega, rfl⟩, smul_eq_mul, mul_one]
  have e2 : (T).coord n (φ ((T).vec 1)) = 0 := by
    rw [h1, map_smul, Table.coord_vec, ite_eq_right (by omega), smul_zero]
  have e3 : (T).coord n (φ ((T).vec n)) = b := by
    rw [h2, map_smul, Table.coord_vec, ite_eq_left ⟨by omega, le_rfl, rfl⟩, smul_eq_mul, mul_one]
  have hr := aut_relations hn h φ
  rw [e1, e2, e3, mul_zero, add_zero] at hr
  refine ⟨e1 ▸ aut_coord_one_ne_zero hn h φ, e3 ▸ aut_coord_last_ne_zero hn h φ, hr.2,
    fun k hk hkn => ?_, h2⟩
  rw [aut_apply_vec hn φ hk hkn, h1, fpow_smul, ← vec_eq_fpow hn hk hkn]

theorem mem_D_iff [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) {φ : (T).Alg ≃ₐ[K] (T).Alg} :
    φ ∈ D K n β γ ↔ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ EigRel n β γ a b ∧ IsDiag φ a b := by
  constructor
  · intro hφ
    obtain ⟨a, ha⟩ := hφ 1 le_rfl (by omega)
    obtain ⟨b, hb⟩ := hφ n (by omega) le_rfl
    exact ⟨a, b, isDiag_of_apply hn h ha hb⟩
  · rintro ⟨a, b, -, -, -, hd⟩
    exact hd.mem_D

theorem diagSub_le_D (R : Subgroup (Kˣ × Kˣ)) : diagSub n β γ R ≤ D K n β γ := by
  rintro φ ⟨p, -, h⟩
  exact h.mem_D

theorem D_eq_diagSub [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) {R : Subgroup (Kˣ × Kˣ)}
    (hR : ∀ a b : Kˣ, EigRel n β γ (a : K) (b : K) → (a, b) ∈ R) :
    D K n β γ = diagSub n β γ R := by
  refine le_antisymm (fun φ hφ => ?_) (diagSub_le_D R)
  obtain ⟨a, b, ha, hb, hr, hd⟩ := (mem_D_iff hn h).1 hφ
  exact ⟨(Units.mk0 a ha, Units.mk0 b hb), hR _ _ hr, hd⟩

theorem diagonal_iff [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (l : ℕ → K) :
    (∃ φ : (T).Alg ≃ₐ[K] (T).Alg, ∀ k, 1 ≤ k → k ≤ n → φ ((T).vec k) = l k • (T).vec k) ↔
      l 1 ≠ 0 ∧ l n ≠ 0 ∧ EigRel n β γ (l 1) (l n) ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → l k = l 1 ^ k := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ha, hb, hr, hd⟩ := isDiag_of_apply hn h (hφ 1 le_rfl (by omega))
      (hφ n (by omega) le_rfl)
    refine ⟨ha, hb, hr, fun k hk hkn => ?_⟩
    exact smul_left_injective K (vec_ne_zero hk (by omega))
      ((hφ k hk (by omega)).symm.trans (hd.1 k hk (by omega)))
  · rintro ⟨ha, hb, hr, hl⟩
    obtain ⟨φ, hφ⟩ := exists_isDiag hn ha hb hr
    refine ⟨φ, fun k hk hkn => ?_⟩
    rcases hkn.lt_or_eq with hkn | rfl
    · rw [hl k hk (by omega)]
      exact hφ.1 k hk hkn
    · exact hφ.2

/-- The group `{t_{a,b} | (a, b) ∈ R}` is a torus if `R` is the image of `(Kˣ)^r` under a pair of
characters. -/
theorem isTorus_diagSub [CharZero K] (hn : 4 ≤ n) {R : Subgroup (Kˣ × Kˣ)} {r : ℕ}
    (χ χ' : Fin r → ℤ)
    (hR : ∀ p, p ∈ R ↔ ∃ z : Fin r → Kˣ, p = (∏ j, z j ^ χ j, ∏ j, z j ^ χ' j))
    (hrel : ∀ p ∈ R, EigRel n β γ (p.1 : K) (p.2 : K)) :
    IsTorus (T).parity (diagSub n β γ R) := by
  have key : ∀ (z : Fin r → Kˣ) (φ : (T).Alg ≃ₐ[K] (T).Alg),
      IsDiag φ ((∏ j, z j ^ χ j : Kˣ) : K) ((∏ j, z j ^ χ' j : Kˣ) : K) → ∀ i : Fin n,
      φ ((T).e i) = ((∏ j, z j ^ (if (i : ℕ) + 1 = n then χ' j else (((i : ℕ) + 1 : ℕ) : ℤ) * χ j) :
        Kˣ) : K) • (T).e i := by
    intro z φ hφ i
    rw [← (T).vec_succ, hφ.apply_vec (by omega) (by omega), eig]
    split_ifs with hi
    · rfl
    · rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
      refine congrArg (fun u : Kˣ => (u : K) • (T).vec ((i : ℕ) + 1))
        (Finset.prod_congr rfl fun j _ => ?_)
      rw [mul_comm ((((i : ℕ) + 1 : ℕ) : ℤ)), zpow_mul, zpow_natCast]
  refine ⟨by rw [superAut_eq_top]; exact le_top, r, n, (T).e,
    fun i j => if (i : ℕ) + 1 = n then χ' j else (((i : ℕ) + 1 : ℕ) : ℤ) * χ j,
    fun z => ?_, ?_⟩
  · have hz := (hR _).2 ⟨z, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_isDiag (β := β) (γ := γ) hn (Units.ne_zero _) (Units.ne_zero _)
      (hrel _ hz)
    exact ⟨φ, ⟨_, hz, hφ⟩, key z φ hφ⟩
  · rintro φ ⟨p, hp, hφ⟩
    obtain ⟨z, rfl⟩ := (hR p).1 hp
    exact ⟨z, key z φ hφ⟩

/-- The normalizer of `{t_{a,b} | (a, b) ∈ R}` is contained in `D` if this group has a generic
element (proof of g:lem:NTfil). -/
theorem normalizer_le_D [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) {R : Subgroup (Kˣ × Kˣ)}
    {a b : Kˣ} (hab : (a, b) ∈ R) (hrel : EigRel n β γ (a : K) (b : K))
    (h1 : ∀ k, 2 ≤ k → k ≤ n - 1 → (a : K) ^ k ≠ a) (h2 : (b : K) ≠ a)
    (h3 : (a : K) ^ (n - 1) ≠ b) :
    Subgroup.normalizer (diagSub n β γ R : Set ((T).Alg ≃ₐ[K] (T).Alg)) ≤ D K n β γ := by
  intro M hM
  obtain ⟨t, ht⟩ := exists_isDiag (β := β) (γ := γ) hn a.ne_zero b.ne_zero hrel
  obtain ⟨⟨a', b'⟩, -, hs⟩ := (Subgroup.mem_normalizer_iff.1 hM t).1 ⟨(a, b), hab, ht⟩
  have hconj : ∀ v, (M * t * M⁻¹) (M v) = M (t v) := fun v => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      show M⁻¹ (M v) = v from M.symm_apply_apply _]
  have hu : ∀ k, 1 ≤ k → k ≤ n → eig n (a' : K) b' k * (T).coord k (M ((T).vec 1)) =
      a * (T).coord k (M ((T).vec 1)) := fun k hk hkn => by
    rw [← hs.coord, hconj, ht.1 1 le_rfl (by omega), map_smul, map_smul, pow_one,
      smul_eq_mul]
  have hy : ∀ k, 1 ≤ k → k ≤ n → eig n (a' : K) b' k * (T).coord k (M ((T).vec n)) =
      b * (T).coord k (M ((T).vec n)) := fun k hk hkn => by
    rw [← hs.coord, hconj, ht.2, map_smul, map_smul, smul_eq_mul]
  have ha : (a' : K) = a := by
    have := mul_right_cancel₀ (aut_coord_one_ne_zero hn h M) (hu 1 le_rfl (by omega))
    rwa [eig, ite_eq_right (by omega), pow_one] at this
  have hb : (b' : K) = b := by
    have := mul_right_cancel₀ (aut_coord_last_ne_zero hn h M) (hy n (by omega) le_rfl)
    rwa [eig, ite_eq_left rfl] at this
  rw [ha, hb] at hu hy
  have e1 : M ((T).vec 1) = (T).coord 1 (M ((T).vec 1)) • (T).vec 1 := by
    refine Table.ext_coord _ fun k hk hkn => ?_
    rw [map_smul, Table.coord_vec, smul_eq_mul]
    rcases hk.eq_or_lt with rfl | hk'
    · rw [ite_eq_left ⟨le_rfl, hkn, rfl⟩, mul_one]
    · rw [ite_eq_right (by omega), mul_zero]
      by_contra hne
      have := mul_right_cancel₀ hne (hu k hk hkn)
      unfold eig at this
      split_ifs at this
      · exact h2 this
      · exact h1 k hk' (by omega) this
  have e2 : M ((T).vec n) = (T).coord n (M ((T).vec n)) • (T).vec n := by
    refine Table.ext_coord _ fun k hk hkn => ?_
    rw [map_smul, Table.coord_vec, smul_eq_mul]
    obtain hk' | rfl | rfl : k < n - 1 ∨ k = n - 1 ∨ k = n := by omega
    · rw [ite_eq_right (by omega), mul_zero]
      exact (mem_W_iff _).1 (aut_last_mem_W hn h M) k hk hk'
    · rw [ite_eq_right (by omega), mul_zero]
      by_contra hne
      have := mul_right_cancel₀ hne (hy _ hk hkn)
      rw [eig, ite_eq_right (by omega)] at this
      exact h3 this
    · rw [ite_eq_left ⟨hk, le_rfl, rfl⟩, mul_one]
  exact (isDiag_of_apply hn h e1 e2).2.2.2.mem_D

/-! ### The degrees of `e_1, …, e_n` (g:eq:homfil) -/

/-- The conditions on the degrees `x = deg e_1`, `y = deg e_n` (after g:eq:homfil):
`y + x = (n-1) x` if `e_n e_1 ≠ 0`, and `2 y = (n-1) x` if `e_n e_n ≠ 0`. -/
def Compat {G : Type*} [AddCommGroup G] (n : ℕ) (β γ : K) (x y : G) : Prop :=
  (β ≠ 0 → y + x = (n - 1) • x) ∧ (γ ≠ 0 → 2 • y = (n - 1) • x)

/-- (g:eq:homfil): if `e_1 ∈ A_x`, then `e_k ∈ A_{kx}` for `k ≤ n - 1`. -/
theorem vec_mem_comp [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (T).parity G) {x : G} (hx : (T).vec 1 ∈ Γ.comp x) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) : (T).vec k ∈ Γ.comp (k • x) := by
  rw [vec_eq_fpow hn hk hkn]
  exact fpow_mem Γ hx hk

/-- The relations between the degrees of `e_1` and `e_n` (after g:eq:homfil). -/
theorem compat_of_homogeneous [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (T).parity G) {x y : G} (hx : (T).vec 1 ∈ Γ.comp x)
    (hy : (T).vec n ∈ Γ.comp y) : Compat n β γ x y := by
  have hp := vec_mem_comp hn Γ hx (by omega : 1 ≤ n - 1) (by omega)
  have hv : (T).vec (n - 1) ≠ 0 := vec_ne_zero (by omega) (by omega)
  constructor
  · intro hβ
    have := Γ.isGrading.mul_mem hy hx
    rw [last_mul_one hn] at this
    exact Γ.isGrading.degree_unique hv ((Submodule.smul_mem_iff _ hβ).1 this) hp
  · intro hγ
    have := Γ.isGrading.mul_mem hy hy
    rw [last_mul_last hn, ← two_nsmul] at this
    exact Γ.isGrading.degree_unique hv ((Submodule.smul_mem_iff _ hγ).1 this) hp

end Fil

open Fil

/-- `2^i = 2^j` only for `i = j` in characteristic `0`. -/
theorem two_pow_inj {K : Type*} [Field K] [CharZero K] {i j : ℕ} (h : (2 : K) ^ i = 2 ^ j) :
    i = j := by
  have h' : ((2 ^ i : ℕ) : K) = ((2 ^ j : ℕ) : K) := by push_cast; exact h
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h')

variable (K : Type*) [Field K] (n : ℕ)

/-- The torus `T = D = {t_{a,b}}` of `F_1^n`. -/
def F1.torus : Subgroup ((F1 K n).Alg ≃ₐ[K] (F1 K n).Alg) := diagSub n 0 0 ⊤

/-- The torus `T = D = {t_{a,a^{n-2}}}` of `F_2^n`. -/
def F2.torus : Subgroup ((F2 K n).Alg ≃ₐ[K] (F2 K n).Alg) :=
  diagSub n 1 0 ((MonoidHom.id Kˣ).prod (powMonoidHom (n - 2))).range

/-- The torus `T = D = {t_{c²,c^{2m-1}}}` of `F_3^{2m}`. -/
def F3.torusEven (m : ℕ) : Subgroup ((F3 K (2 * m)).Alg ≃ₐ[K] (F3 K (2 * m)).Alg) :=
  diagSub (2 * m) 0 1 ((powMonoidHom 2).prod (powMonoidHom (2 * m - 1))).range

/-- The torus `T = {t_{a,a^m}}` of `F_3^{2m+1}`. -/
def F3.torusOdd (m : ℕ) : Subgroup ((F3 K (2 * m + 1)).Alg ≃ₐ[K] (F3 K (2 * m + 1)).Alg) :=
  diagSub (2 * m + 1) 0 1 ((MonoidHom.id Kˣ).prod (powMonoidHom m)).range

variable {K n}

theorem F1.mem_torus_iff (φ : (F1 K n).Alg ≃ₐ[K] (F1 K n).Alg) :
    φ ∈ F1.torus K n ↔ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ IsDiag φ a b := by
  constructor
  · rintro ⟨p, -, h⟩
    exact ⟨_, _, p.1.ne_zero, p.2.ne_zero, h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨(Units.mk0 a ha, Units.mk0 b hb), trivial, h⟩

theorem F2.mem_torus_iff (φ : (F2 K n).Alg ≃ₐ[K] (F2 K n).Alg) :
    φ ∈ F2.torus K n ↔ ∃ a : K, a ≠ 0 ∧ IsDiag φ a (a ^ (n - 2)) := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, a.ne_zero, by simpa using h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨Units.mk0 a ha, rfl⟩, by simpa using h⟩

theorem F3.mem_torusEven_iff {m : ℕ} (φ : (F3 K (2 * m)).Alg ≃ₐ[K] (F3 K (2 * m)).Alg) :
    φ ∈ F3.torusEven K m ↔ ∃ c : K, c ≠ 0 ∧ IsDiag φ (c ^ 2) (c ^ (2 * m - 1)) := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, a.ne_zero, by simpa using h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨Units.mk0 a ha, rfl⟩, by simpa using h⟩

theorem F3.mem_torusOdd_iff {m : ℕ} (φ : (F3 K (2 * m + 1)).Alg ≃ₐ[K] (F3 K (2 * m + 1)).Alg) :
    φ ∈ F3.torusOdd K m ↔ ∃ a : K, a ≠ 0 ∧ IsDiag φ a (a ^ m) := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, a.ne_zero, by simpa using h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨Units.mk0 a ha, rfl⟩, by simpa using h⟩

theorem F2.rel_iff (hn : 4 ≤ n) {a b : K} (ha : a ≠ 0) : EigRel n 1 0 a b ↔ b = a ^ (n - 2) := by
  rw [EigRel, show n - 1 = n - 2 + 1 by omega, pow_succ]
  simp [ha]

theorem F3.rel_iff {a b : K} : EigRel n 0 1 a b ↔ b ^ 2 = a ^ (n - 1) := by
  simp [EigRel, pow_two]

theorem F3.ne_zero_of_sq {a b : K} (ha : a ≠ 0) (hb : b ^ 2 = a ^ (n - 1)) : b ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero] at hb
  exact pow_ne_zero _ ha hb.symm

variable [CharZero K]

/-! ### Diagonal automorphisms (after g:prop:autF) -/

/-- The operator `e_k ↦ λ_k e_k` is an automorphism of `F_1^n` iff `λ_k = λ_1^k` for `k ≤ n - 1`
(`λ_n` is arbitrary; `λ_1, λ_n ≠ 0`). -/
theorem F1.diagonal_iff (hn : 4 ≤ n) (l : ℕ → K) :
    (∃ φ : (F1 K n).Alg ≃ₐ[K] (F1 K n).Alg,
      ∀ k, 1 ≤ k → k ≤ n → φ ((F1 K n).vec k) = l k • (F1 K n).vec k) ↔
    l 1 ≠ 0 ∧ l n ≠ 0 ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → l k = l 1 ^ k := by
  refine (Fil.diagonal_iff hn isF1 l).trans ?_
  simp [EigRel]

/-- The operator `e_k ↦ λ_k e_k` is an automorphism of `F_2^n` iff `λ_k = λ_1^k` for `k ≤ n - 1`
and `λ_n = λ_1^{n-2}` (`λ_1 ≠ 0`). -/
theorem F2.diagonal_iff (hn : 4 ≤ n) (l : ℕ → K) :
    (∃ φ : (F2 K n).Alg ≃ₐ[K] (F2 K n).Alg,
      ∀ k, 1 ≤ k → k ≤ n → φ ((F2 K n).vec k) = l k • (F2 K n).vec k) ↔
    l 1 ≠ 0 ∧ l n = l 1 ^ (n - 2) ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → l k = l 1 ^ k := by
  refine (Fil.diagonal_iff hn isF2 l).trans (and_congr_right fun ha => ?_)
  rw [F2.rel_iff hn ha]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨h.1 ▸ pow_ne_zero _ ha, h⟩

/-- The operator `e_k ↦ λ_k e_k` is an automorphism of `F_3^n` iff `λ_k = λ_1^k` for `k ≤ n - 1`
and `λ_n² = λ_1^{n-1}` (`λ_1 ≠ 0`). -/
theorem F3.diagonal_iff (hn : 4 ≤ n) (l : ℕ → K) :
    (∃ φ : (F3 K n).Alg ≃ₐ[K] (F3 K n).Alg,
      ∀ k, 1 ≤ k → k ≤ n → φ ((F3 K n).vec k) = l k • (F3 K n).vec k) ↔
    l 1 ≠ 0 ∧ l n ^ 2 = l 1 ^ (n - 1) ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → l k = l 1 ^ k := by
  refine (Fil.diagonal_iff hn isF3 l).trans (and_congr_right fun ha => ?_)
  rw [F3.rel_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨F3.ne_zero_of_sq ha h.1, h⟩

/-- The table after (g:prop:autF): for `F_1^n`, `T = D`. -/
theorem F1.D_eq (hn : 4 ≤ n) : D K n 0 0 = F1.torus K n := by
  exact D_eq_diagSub hn isF1 fun _ _ _ => trivial

/-- The table after (g:prop:autF): for `F_2^n`, `T = D`. -/
theorem F2.D_eq (hn : 4 ≤ n) : D K n 1 0 = F2.torus K n := by
  refine D_eq_diagSub hn isF2 fun a b h => ⟨a, Prod.ext rfl (Units.ext ?_)⟩
  simpa using ((F2.rel_iff hn a.ne_zero).1 h).symm

/-- The table after (g:prop:autF): for `F_3^{2m}`, `T = D`. -/
theorem F3.D_eq_even {m : ℕ} (hm : 2 ≤ m) : D K (2 * m) 0 1 = F3.torusEven K m := by
  refine D_eq_diagSub (by omega) isF3 fun a b h => ?_
  have h' : b ^ 2 = a ^ (2 * m - 1) := Units.ext (by simpa using F3.rel_iff.1 h)
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h'
  have hc : (b * (a ^ m)⁻¹) ^ 2 = a := by
    rw [mul_pow, h', inv_pow, ← pow_mul, mul_comm m 2, pow_succ, mul_right_comm, mul_inv_cancel,
      one_mul]
  refine ⟨b * (a ^ m)⁻¹, Prod.ext hc ?_⟩
  change (b * (a ^ m)⁻¹) ^ (2 * (m + 1) - 1) = b
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul, hc, mul_comm b,
    mul_inv_cancel_left]

/-- The table after (g:prop:autF): for `F_3^{2m+1}`, `D = {t_{a, ± a^m}}`. -/
theorem F3.mem_D_odd_iff {m : ℕ} (hm : 2 ≤ m)
    (φ : (F3 K (2 * m + 1)).Alg ≃ₐ[K] (F3 K (2 * m + 1)).Alg) :
    φ ∈ D K (2 * m + 1) 0 1 ↔
      ∃ a : K, a ≠ 0 ∧ (IsDiag φ a (a ^ m) ∨ IsDiag φ a (-a ^ m)) := by
  constructor
  · intro h
    obtain ⟨a, b, ha, -, hr, hd⟩ := (mem_D_iff (by omega) isF3).1 h
    have hb := F3.rel_iff.1 hr
    rw [show 2 * m + 1 - 1 = m * 2 by omega, pow_mul] at hb
    refine ⟨a, ha, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  · rintro ⟨a, -, hd | hd⟩ <;> exact IsDiag.mem_D hd

/-- Every `t_{a,b}`, `a, b ≠ 0`, is an automorphism of `F_1^n`. -/
theorem F1.exists_t (hn : 4 ≤ n) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ φ : (F1 K n).Alg ≃ₐ[K] (F1 K n).Alg, Fil.IsDiag (β := 0) (γ := 0) φ a b := by
  exact exists_isDiag hn ha hb (by simp [EigRel])

/-- Every `t_{a,a^{n-2}}`, `a ≠ 0`, is an automorphism of `F_2^n`. -/
theorem F2.exists_t (hn : 4 ≤ n) {a : K} (ha : a ≠ 0) :
    ∃ φ : (F2 K n).Alg ≃ₐ[K] (F2 K n).Alg, Fil.IsDiag (β := 1) (γ := 0) φ a (a ^ (n - 2)) := by
  exact exists_isDiag hn ha (pow_ne_zero _ ha) ((F2.rel_iff hn ha).2 rfl)

/-- Every `t_{a,b}` with `a ≠ 0` and `b² = a^{n-1}` is an automorphism of `F_3^n`. -/
theorem F3.exists_t (hn : 4 ≤ n) {a b : K} (ha : a ≠ 0) (hb : b ^ 2 = a ^ (n - 1)) :
    ∃ φ : (F3 K n).Alg ≃ₐ[K] (F3 K n).Alg, Fil.IsDiag (β := 0) (γ := 1) φ a b := by
  exact exists_isDiag hn ha (F3.ne_zero_of_sq ha hb) (F3.rel_iff.2 hb)

/-! ### Tori and their normalizers (g:lem:NTfil) -/

theorem F1.isTorus (hn : 4 ≤ n) : IsTorus (F1 K n).parity (F1.torus K n) := by
  refine isTorus_diagSub (r := 2) hn ![1, 0] ![0, 1] (fun p => ?_) fun p _ => by simp [EigRel]
  exact ⟨fun _ => ⟨![p.1, p.2], by simp⟩, fun _ => trivial⟩

theorem F2.isTorus (hn : 4 ≤ n) : IsTorus (F2 K n).parity (F2.torus K n) := by
  refine isTorus_diagSub (r := 1) hn (fun _ => 1) (fun _ => ((n - 2 : ℕ) : ℤ)) (fun p => ?_) ?_
  · constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z 0, by simp⟩
  · rintro _ ⟨a, rfl⟩
    exact (F2.rel_iff hn (Units.ne_zero _)).2 (by simp)

theorem F3.isTorus_even {m : ℕ} (hm : 2 ≤ m) :
    IsTorus (F3 K (2 * m)).parity (F3.torusEven K m) := by
  refine isTorus_diagSub (r := 1) (by omega) (fun _ => ((2 : ℕ) : ℤ))
    (fun _ => ((2 * m - 1 : ℕ) : ℤ)) (fun p => ?_) ?_
  · constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, by simp only [Fin.prod_univ_one, zpow_natCast]; rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z 0, by simp only [Fin.prod_univ_one, zpow_natCast]; rfl⟩
  · rintro _ ⟨a, rfl⟩
    refine F3.rel_iff.2 ?_
    simp only [MonoidHom.prod_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val]
    rw [← pow_mul, ← pow_mul, mul_comm]

theorem F3.isTorus_odd {m : ℕ} (hm : 2 ≤ m) :
    IsTorus (F3 K (2 * m + 1)).parity (F3.torusOdd K m) := by
  refine isTorus_diagSub (r := 1) (by omega) (fun _ => 1) (fun _ => (m : ℤ)) (fun p => ?_) ?_
  · constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z 0, by simp⟩
  · rintro _ ⟨a, rfl⟩
    refine F3.rel_iff.2 ?_
    simp only [MonoidHom.prod_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val,
      MonoidHom.id_apply]
    rw [← pow_mul]
    congr 1
    omega

/-- Lemma (g:lem:NTfil), (A): `N(T) = T` for `F_1^n`. -/
theorem F1.normalizer_torus (hn : 4 ≤ n) :
    Subgroup.normalizer (F1.torus K n : Set ((F1 K n).Alg ≃ₐ[K] (F1 K n).Alg)) =
      F1.torus K n := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  refine (normalizer_le_D (a := Units.mk0 2 two_ne_zero) (b := 1) hn isF1 trivial (by simp [EigRel])
    ?_ ?_ ?_).trans (F1.D_eq hn).le
  · intro k hk _ h
    have := two_pow_inj (K := K) (i := k) (j := 1) (by simpa using h)
    omega
  · intro h
    have := two_pow_inj (K := K) (i := 0) (j := 1) (by simp at h)
    omega
  · intro h
    have := two_pow_inj (K := K) (i := n - 1) (j := 0)
      (by simpa only [pow_zero, Units.val_mk0, Units.val_one] using h)
    omega

/-- Lemma (g:lem:NTfil), (A): `N(T) = T` for `F_2^n`. -/
theorem F2.normalizer_torus (hn : 4 ≤ n) :
    Subgroup.normalizer (F2.torus K n : Set ((F2 K n).Alg ≃ₐ[K] (F2 K n).Alg)) =
      F2.torus K n := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  refine (normalizer_le_D (R := ((MonoidHom.id Kˣ).prod (powMonoidHom (n - 2))).range)
    (a := Units.mk0 2 two_ne_zero) (b := Units.mk0 2 two_ne_zero ^ (n - 2)) hn isF2
    ⟨Units.mk0 2 two_ne_zero, rfl⟩ ((F2.rel_iff hn (Units.ne_zero _)).2 (by simp))
    ?_ ?_ ?_).trans (F2.D_eq hn).le
  · intro k hk _ h
    have := two_pow_inj (K := K) (i := k) (j := 1) (by simpa using h)
    omega
  · intro h
    have := two_pow_inj (K := K) (i := n - 2) (j := 1) (by simpa using h)
    omega
  · intro h
    have := two_pow_inj (K := K) (i := n - 1) (j := n - 2) (by simpa using h)
    omega

/-- Lemma (g:lem:NTfil), (A): `N(T) = T` for `F_3^{2m}`. -/
theorem F3.normalizer_torusEven {m : ℕ} (hm : 2 ≤ m) :
    Subgroup.normalizer
      (F3.torusEven K m : Set ((F3 K (2 * m)).Alg ≃ₐ[K] (F3 K (2 * m)).Alg)) =
      F3.torusEven K m := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  obtain ⟨c, hc⟩ : ∃ c : Kˣ, (c : K) = 2 := ⟨Units.mk0 2 two_ne_zero, rfl⟩
  have e1 : ((c ^ 2 : Kˣ) : K) = 2 ^ 2 := by rw [Units.val_pow_eq_pow_val, hc]
  have e2 : ((c ^ (2 * m - 1) : Kˣ) : K) = 2 ^ (2 * m - 1) := by rw [Units.val_pow_eq_pow_val, hc]
  have hR : (c ^ 2, c ^ (2 * m - 1)) ∈
      ((powMonoidHom 2).prod (powMonoidHom (2 * m - 1)) : Kˣ →* Kˣ × Kˣ).range := ⟨c, rfl⟩
  generalize c ^ 2 = a at e1 hR
  generalize c ^ (2 * m - 1) = b at e2 hR
  have hle := normalizer_le_D (β := 0) (γ := 1) (by omega : 4 ≤ 2 * m) isF3 hR
    (F3.rel_iff.2 (by rw [e1, e2, ← pow_mul, ← pow_mul, mul_comm]))
    (fun k hk _ h => by
      rw [e1, ← pow_mul] at h
      have := two_pow_inj h
      omega)
    (fun h => by
      rw [e1, e2] at h
      have := two_pow_inj h
      omega)
    (fun h => by
      rw [e1, e2, ← pow_mul] at h
      have := two_pow_inj h
      omega)
  exact hle.trans (F3.D_eq_even hm).le

/-- Lemma (g:lem:NTfil), (B): `N(T) = D ⊋ T` for `F_3^{2m+1}`. -/
theorem F3.normalizer_torusOdd {m : ℕ} (hm : 2 ≤ m) :
    Subgroup.normalizer
      (F3.torusOdd K m : Set ((F3 K (2 * m + 1)).Alg ≃ₐ[K] (F3 K (2 * m + 1)).Alg)) =
      D K (2 * m + 1) 0 1 ∧ F3.torusOdd K m < D K (2 * m + 1) 0 1 := by
  have hle : F3.torusOdd K m ≤ D K (2 * m + 1) 0 1 := diagSub_le_D _
  refine ⟨le_antisymm ?_ (D_le_normalizer hle), lt_of_le_of_ne hle fun he => ?_⟩
  · refine normalizer_le_D (R := ((MonoidHom.id Kˣ).prod (powMonoidHom m)).range)
      (a := Units.mk0 2 two_ne_zero) (b := Units.mk0 2 two_ne_zero ^ m)
      (by omega) isF3 ⟨Units.mk0 2 two_ne_zero, rfl⟩ (F3.rel_iff.2 ?_) ?_ ?_ ?_
    · simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [← pow_mul]
      congr 1
      omega
    · intro k hk _ h
      have := two_pow_inj (K := K) (i := k) (j := 1) (by simpa using h)
      omega
    · intro h
      have := two_pow_inj (K := K) (i := m) (j := 1) (by simpa using h)
      omega
    · intro h
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h
      have := two_pow_inj h
      omega
  · obtain ⟨φ, hφ⟩ := F3.exists_t (K := K) (n := 2 * m + 1) (by omega) (a := 1) (b := -1)
      one_ne_zero (by simp)
    have hφT : φ ∈ F3.torusOdd K m := he ▸ hφ.mem_D
    obtain ⟨a, -, ha⟩ := (F3.mem_torusOdd_iff φ).1 hφT
    obtain ⟨rfl, hb⟩ := hφ.unique (by omega) ha
    rw [one_pow, neg_eq_iff_add_eq_zero] at hb
    norm_num at hb

/-- The torus `T` of `F_1^n` is maximal (after g:lem:NTfil). -/
theorem F1.isMaximalTorus (hn : 4 ≤ n) : IsMaximalTorus (F1 K n).parity (F1.torus K n) := by
  refine ⟨F1.isTorus hn, fun S hS hTS => le_antisymm ?_ hTS⟩
  exact (hS.le_normalizer hTS).trans (F1.normalizer_torus hn).le

/-- The torus `T` of `F_2^n` is maximal (after g:lem:NTfil). -/
theorem F2.isMaximalTorus (hn : 4 ≤ n) : IsMaximalTorus (F2 K n).parity (F2.torus K n) := by
  refine ⟨F2.isTorus hn, fun S hS hTS => le_antisymm ?_ hTS⟩
  exact (hS.le_normalizer hTS).trans (F2.normalizer_torus hn).le

/-- The torus `T` of `F_3^{2m}` is maximal (after g:lem:NTfil). -/
theorem F3.isMaximalTorus_even {m : ℕ} (hm : 2 ≤ m) :
    IsMaximalTorus (F3 K (2 * m)).parity (F3.torusEven K m) := by
  refine ⟨F3.isTorus_even hm, fun S hS hTS => le_antisymm ?_ hTS⟩
  exact (hS.le_normalizer hTS).trans (F3.normalizer_torusEven hm).le

/-- The torus `T` of `F_3^{2m+1}` is maximal (after g:lem:NTfil). -/
theorem F3.isMaximalTorus_odd {m : ℕ} (hm : 2 ≤ m) :
    IsMaximalTorus (F3 K (2 * m + 1)).parity (F3.torusOdd K m) := by
  refine ⟨F3.isTorus_odd hm, fun S hS hTS => le_antisymm (fun s hs => ?_) hTS⟩
  have hSD : S ≤ D K (2 * m + 1) 0 1 :=
    (hS.le_normalizer hTS).trans (F3.normalizer_torusOdd hm).1.le
  obtain ⟨r, Γ, hΓ⟩ := hS.exists_weight_grading isSuperalgebra
  choose! c hc using fun q (hq : q ∈ S) => hSD hq
  obtain ⟨x, -, hx⟩ := hΓ.exists_mem (vec_ne_zero le_rfl (by omega))
    (μ := fun q => c q 1) fun q hq => hc q hq 1 le_rfl (by omega)
  obtain ⟨y, hyS, hy⟩ := hΓ.exists_mem (vec_ne_zero (by omega) le_rfl)
    (μ := fun q => c q (2 * m + 1)) fun q hq => hc q hq _ (by omega) le_rfl
  have hcomp := (compat_of_homogeneous (by omega) Γ hx hy).2 one_ne_zero
  have hxy : y = m • x := by
    funext j
    have := congrFun hcomp j
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
      at this ⊢
    linarith
  have hm' := vec_mem_comp (by omega) Γ hx (by omega : 1 ≤ m) (by omega)
  rw [← hxy] at hm'
  obtain ⟨χ, hχ⟩ := hΓ y hyS
  obtain ⟨a, b, ha, -, -, hd⟩ := (mem_D_iff (by omega) isF3).1 (hSD hs)
  have e1 : a ^ m = χ s := smul_left_injective K (vec_ne_zero (by omega) (by omega))
    ((hd.1 m (by omega) (by omega)).symm.trans ((hχ _).1 hm' s hs))
  have e2 : b = χ s := smul_left_injective K (vec_ne_zero (by omega) le_rfl)
    (hd.2.symm.trans ((hχ _).1 hy s hs))
  refine (F3.mem_torusOdd_iff s).2 ⟨a, ha, ?_⟩
  rw [e1, ← e2]
  exact hd

end ZinbielGradings
