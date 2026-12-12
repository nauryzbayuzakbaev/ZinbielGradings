import ZinbielGradings.SuperFil.Aut

/-!
# The normal form of a grading of a filiform Zinbiel superalgebra (Section 5.7)

Theorem (gs:thm:normal).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace SFil

variable {K : Type*} [Field K] {n : ℕ}

section General

variable {c : ℕ → ℕ → ℕ} {p : ℕ → ZMod 2} {q : ZMod 2} {l₁ l₂ ω : K} {s : ℕ}
  {G : Type*} [AddCommGroup G]

local notation "T" => extTable K n c p q l₁ l₂ ω s
local notation "E" => extE (n := n) c p q l₁ l₂ ω s

namespace Adm

/-- If `c_1(u) = 1`, `v ∈ ⟨ℓ_1(u), …, ℓ_N(u)⟩` and `u v = 0`, then `v ∈ K e_N`. -/
theorem exists_of_mul_eq_zero (h : Adm K n c p q l₁ l₂ ω s) {u v : (T).Alg}
    (ha : (T).coord 1 u = 1) (hv : v ∈ Submodule.span K (lpow u '' Set.Icc 1 (n - 1)))
    (huv : u * v = 0) : ∃ ν : K, v = ν • (T).vec (n - 1) := by
  have hn := h.hn
  have hu2 := h.sub_mem_two u
  rw [ha] at hu2
  have h1 : ∃ a : K, v - a • E 1 - (a * (T).coord n u) • (T).vec n ∈ leftPow K (T).Alg 2 := by
    clear huv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      rcases hk.1.eq_or_lt with rfl | hk2
      · refine ⟨1, ?_⟩
        rw [sub_sub, one_mul]
        exact hu2
      · refine ⟨0, ?_⟩
        rw [zero_mul, zero_smul, zero_smul, sub_zero, sub_zero]
        exact leftPow_anti (by omega) hk2 (lpow_mem_leftPow u hk.1)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, hx⟩ := hx
      obtain ⟨b, hy⟩ := hy
      refine ⟨a + b, ?_⟩
      convert add_mem hx hy using 1
      rw [add_smul, add_mul, add_smul]
      abel
    | smul d x _ hx =>
      obtain ⟨a, hx⟩ := hx
      refine ⟨d * a, ?_⟩
      convert Submodule.smul_mem _ d hx using 1
      rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_assoc]
  have h2 : v ∈ leftPow K (T).Alg 2 := by
    obtain ⟨a, hv⟩ := h1
    have e1 : a • E 2 ∈ leftPow K (T).Alg 3 := by
      have e2 := h.ext.mul_mem le_rfl (by omega) (by omega) (by omega : 3 ≤ 1 + 2)
        (Filtration.mem_one u) hv
      rw [mul_sub, mul_sub, huv, mul_smul_comm, mul_smul_comm, h.ext.X_mul_f hu2, zero_sub] at e2
      have e3 := h.ext.X_mul_E hn hu2 (le_refl 1)
      have e4 : ((T).coord n u * ω) • E s ∈ leftPow K (T).Alg 3 :=
        Submodule.smul_mem _ _ (leftPow_anti (by omega) (by have := h.four_le; omega)
          (h.ext.mem (by have := h.four_le; omega)))
      have e5 := neg_mem (add_mem (add_mem e2 (Submodule.smul_mem _ a e3))
        (Submodule.smul_mem _ (a * (T).coord n u) e4))
      convert e5 using 1
      rw [one_smul, smul_sub]
      abel
    have ha0 := h.ext.smul_eq_zero (by omega) (by omega) e1
    rw [ha0] at hv
    simpa using hv
  have h3 : ∀ k, 2 ≤ k → k ≤ n - 1 → v ∈ leftPow K (T).Alg k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h2
    | succ k hk ih =>
      intro hkn
      have hv := ih (by omega)
      obtain ⟨a, hb⟩ := Filtration.exists_smul_sub_mem h.ext.filiform hk (by omega)
        (h.ext.mem (by omega)) (h.ext.not_mem k (by omega) (by omega)) hv
      have e1 : a • E (k + 1) ∈ leftPow K (T).Alg (k + 1 + 1) := by
        have e2 := h.ext.mul_mem le_rfl (by omega) (by omega) (by omega : k + 2 ≤ 1 + (k + 1))
          (Filtration.mem_one u) hb
        rw [mul_sub, huv, mul_smul_comm, zero_sub] at e2
        have e3 := h.ext.X_mul_E hn hu2 (by omega : 1 ≤ k)
        have e5 := neg_mem (add_mem e2 (Submodule.smul_mem _ a e3))
        convert e5 using 1
        rw [one_smul, smul_sub]
        abel
      have ha0 := h.ext.smul_eq_zero (by omega) (by omega) e1
      rw [ha0, zero_smul, sub_zero] at hb
      exact hb
  obtain ⟨a, hb⟩ := Filtration.exists_smul_sub_mem h.ext.filiform (by omega) (le_refl (n - 1))
    (h.ext.mem (by omega)) (h.ext.not_mem (n - 1) (by omega) le_rfl) (h3 (n - 1) (by omega) le_rfl)
  refine ⟨a, ?_⟩
  rw [← extE_of_lt c p q l₁ l₂ ω s (by omega : n - 1 < n)]
  exact sub_eq_zero.1 (h.ext.eq_zero hn (by omega) hb)

/-- The element `F = e_n - ω c_n(u) e_{s-1}` satisfies `u F = 0`. -/
theorem mul_last_eq_zero (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (hu : u ∈ (T).parity (p 1))
    (ha : (T).coord 1 u = 1) :
    u * ((T).vec n - (ω * (T).coord n u) • (T).vec (s - 1)) = 0 := by
  have hn := h.hn
  have hs := h.four_le
  have hsn := h.lt
  have hu2 := h.sub_mem_two u
  rw [ha] at hu2
  have e1 : u * (T).vec (s - 1) = (T).vec s := by
    have e2 := h.ext.X_mul_E hn hu2 (by omega : 1 ≤ s - 1)
    rw [one_smul, show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega,
      extE_of_lt _ _ _ _ _ _ _ (by omega), extE_of_lt _ _ _ _ _ _ _ hsn] at e2
    rcases h.idx with hs1 | ⟨hs1, -⟩
    · exact sub_eq_zero.1 (h.ext.eq_zero hn (by omega) e2)
    · refine sub_eq_zero.1 (Table.ext_coord _ fun k hk hkn => ?_)
      rw [map_zero]
      by_cases hk' : k = n - 1
      · have e3 := h.super.mul_mem hu (h.vec_mem_parity (k := s - 1) (by omega) (by omega))
        have e4 : p 1 + p (s - 1) = p s := by
          rw [h.par (s - 1), h.par s, ← succ_nsmul', show s - 1 + 1 = s by omega]
        rw [e4] at e3
        have e5 := h.vec_mem_parity (k := s) (by omega) hsn
        exact h.coord_eq_zero (sub_mem e3 e5) hk (by omega) (by rw [hk', hs1]; exact h.pred hs1)
      · exact (h.mem_leftPow_iff (by omega) _).1 e2 k hk hkn (by omega)
  rw [mul_sub, mul_smul_comm, e1, h.ext.X_mul_f hu2, extE_of_lt _ _ _ _ _ _ _ hsn, mul_comm ω,
    sub_self]

/-- The computation of Steps 2 and 4 in the proof of (gs:thm:normal): if `u ∈ A_x` is homogeneous of
parity `p` and `c_1(u) = 1`, then `e_n - ω c_n(u) e_{s-1} + ν e_N` is homogeneous for some `ν`. -/
theorem exists_last (h : Adm K n c p q l₁ l₂ ω s) (Γ : Grading (T).parity G) {u : (T).Alg} {x : G}
    (hu : u ∈ (T).parity (p 1)) (hx : u ∈ Γ.comp x) (ha : (T).coord 1 u = 1) :
    ∃ (y : G) (ν : K), (T).vec n - (ω * (T).coord n u) • (T).vec (s - 1) + ν • (T).vec (n - 1) ∈
      Γ.comp y ∧ (ν ≠ 0 → p (n - 1) = q) := by
  have hn := h.hn
  have hs := h.four_le
  have hsn := h.lt
  set r := (T).coord n u with hr
  have hF := h.mul_last_eq_zero hu ha
  rw [← hr] at hF
  have hFq : (T).vec n - (ω * r) • (T).vec (s - 1) ∈ (T).parity q := by
    refine sub_mem h.last_mem_parity ?_
    by_cases h0 : ω * r = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · have hω := left_ne_zero_of_mul h0
      have hq : q = p 1 := by
        by_contra hq
        exact right_ne_zero_of_mul h0 (h.coord_last_eq_zero hu hq)
      have e1 := h.vec_mem_parity (k := s - 1) (by omega) (by omega)
      have e2 : p (s - 1) = q := by
        rcases h.idx with hs1 | ⟨hs1, -⟩
        · rw [← (h.kappa hω hq hs1).2, show s - 1 = n - 2 by omega]
        · rw [← (h.last hω hs1).2.2.2.2.1, show s - 1 = n - 3 by omega]
      rw [e2] at e1
      exact Submodule.smul_mem _ _ e1
  obtain ⟨F, hFdef⟩ : ∃ F, F = (T).vec n - (ω * r) • (T).vec (s - 1) := ⟨_, rfl⟩
  rw [← hFdef] at hF hFq ⊢
  have hF1 : (T).coord 1 F = 0 := by
    rw [hFdef, map_sub, map_smul, Table.coord_vec, Table.coord_vec, ite_eq_right (by omega),
      ite_eq_right (by omega), smul_zero, sub_zero]
  have hFn : (T).coord n F = 1 := by
    rw [hFdef, map_sub, map_smul, Table.coord_vec, Table.coord_vec, ite_eq_left (by omega),
      ite_eq_right (by omega), smul_zero, sub_zero]
  -- a homogeneous element `w` with `c_n(w) - r c_1(w) = 1`
  obtain ⟨y, w, -, hwy, -, hw⟩ := Γ.exists_homogeneous_ne_zero h.super
    Γ.isGrading.isGradedSubspace_top h.super.isGradedSubspace_top
    ((T).coord n - r • (T).coord 1) q (fun z hz => by
      have hq1 : q ≠ q + 1 := by
        intro hq; exact one_ne_zero (left_eq_add.1 hq)
      rw [LinearMap.sub_apply, LinearMap.smul_apply, h.coord_last_eq_zero hz hq1, zero_sub,
        neg_eq_zero, smul_eq_mul]
      by_cases hq : q = p 1
      · rw [h.coord_eq_zero hz le_rfl (by omega) (by rw [← hq]; exact hq1), mul_zero]
      · rw [hr, h.coord_last_eq_zero hu hq, zero_mul]) (w := (T).vec n) Submodule.mem_top (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Table.coord_vec, Table.coord_vec,
        ite_eq_left (by omega), ite_eq_right (by omega), smul_zero, sub_zero]
      exact one_ne_zero)
  obtain ⟨w, hwy, hw⟩ : ∃ w ∈ Γ.comp y, (T).coord n w - r * (T).coord 1 w = 1 := by
    refine ⟨(((T).coord n - r • (T).coord 1) w)⁻¹ • w, Submodule.smul_mem _ _ hwy, ?_⟩
    have := inv_mul_cancel₀ hw
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination this
  have hℓ : ∀ k, 1 ≤ k → lpow u k ∈ Γ.comp (k • x) := fun k hk => lpow_mem Γ.isGrading hx hk
  set V := Submodule.span K (lpow u '' Set.Icc 1 (n - 1)) with hV
  have hz : w - F ∈ V := by
    have e1 : w - F - (T).coord 1 w • u ∈ leftPow K (T).Alg 2 := by
      rw [h.mem_leftPow_iff le_rfl]
      intro m hm hmn hm2
      obtain rfl | rfl : m = 1 ∨ m = n := by omega
      · rw [map_sub, map_sub, map_smul, hF1, ha, smul_eq_mul]; ring
      · rw [map_sub, map_sub, map_smul, hFn, ← hr, smul_eq_mul]
        linear_combination hw
    rw [h.two_eq_span (u := u) (by rw [ha]; exact one_ne_zero)] at e1
    have e2 := add_mem (Submodule.span_mono (Set.image_mono
      (Set.Icc_subset_Icc_left (by omega : 1 ≤ 2))) e1 : _ ∈ V)
      (Submodule.smul_mem V ((T).coord 1 w)
        (Submodule.subset_span ⟨1, ⟨le_rfl, by omega⟩, rfl⟩ : lpow u 1 ∈ V))
    change _ + (T).coord 1 w • u ∈ V at e2
    rwa [sub_add_cancel] at e2
  have hπ : ∀ z ∈ V, Γ.isGrading.component y z ∈ V := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      by_cases hky : k • x = y
      · rw [Γ.isGrading.component_of_mem (hky ▸ hℓ k hk.1)]
        exact Submodule.subset_span ⟨k, hk, rfl⟩
      · rw [Γ.isGrading.component_of_mem_ne (hℓ k hk.1) hky]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul d a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have huw : u * (w - F) = u * w := by rw [mul_sub, hF, sub_zero]
  obtain ⟨ν, hν⟩ := h.exists_of_mul_eq_zero ha
    (v := w - F - Γ.isGrading.component y (w - F)) (sub_mem hz (hπ _ hz)) (by
      rw [mul_sub, ← Γ.isGrading.component_mul_of_mem_left y hx, huw,
        Γ.isGrading.component_of_mem, sub_self]
      rw [add_comm]
      exact Γ.isGrading.mul_mem hx hwy)
  have hm : F + ν • (T).vec (n - 1) ∈ Γ.comp y := by
    rw [← hν]
    have := sub_mem hwy (Γ.isGrading.component_mem y (w - F))
    convert this using 1
    abel
  by_cases hpq : p (n - 1) = q
  · exact ⟨y, ν, hm, fun _ => hpq⟩
  · refine ⟨y, 0, ?_, fun h0 => absurd rfl h0⟩
    have := (h.super.isGradedSubspace_iff _).1 (Γ.parity y) _ hm q
    rw [map_add, h.super.component_of_mem hFq, h.super.component_of_mem_ne
      (Submodule.smul_mem _ _ (h.vec_mem_parity (by omega) (by omega))) hpq] at this
    rwa [zero_smul]

/-- Steps 1 and 2 in the proof of (gs:thm:normal). -/
theorem exists_head (h : Adm K n c p q l₁ l₂ ω s) (Γ : Grading (T).parity G) :
    ∃ (x : G) (u : (T).Alg), u ∈ (T).parity (p 1) ∧ u ∈ Γ.comp x ∧ (T).coord 1 u = 1 ∧
      (s = n - 2 → ω * (T).coord n u = 0) := by
  have hn := h.hn
  obtain ⟨x, u, hu, hx, ha⟩ : ∃ (x : G) (u : (T).Alg), u ∈ (T).parity (p 1) ∧ u ∈ Γ.comp x ∧
      (T).coord 1 u = 1 := by
    obtain ⟨x, u, -, hx, hu, ha⟩ := Γ.exists_homogeneous_ne_zero h.super
      Γ.isGrading.isGradedSubspace_top h.super.isGradedSubspace_top ((T).coord 1) (p 1)
      (fun z hz => h.coord_eq_zero hz le_rfl (by omega) (by
        intro hq; exact one_ne_zero (left_eq_add.1 hq))) (w := (T).vec 1) Submodule.mem_top (by
        rw [Table.coord_vec, ite_eq_left (by omega)]; exact one_ne_zero)
    refine ⟨x, ((T).coord 1 u)⁻¹ • u, Submodule.smul_mem _ _ hu, Submodule.smul_mem _ _ hx, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha]
  by_cases h0 : s = n - 2 ∧ ω * (T).coord n u ≠ 0
  swap
  · exact ⟨x, u, hu, hx, ha, fun hs => by by_contra h1; exact h0 ⟨hs, h1⟩⟩
  obtain ⟨hs, h0⟩ := h0
  have hn6 : 6 ≤ n := by have := h.four_le; omega
  have hω := left_ne_zero_of_mul h0
  obtain ⟨-, hl2, hc, hq, -, -⟩ := h.last hω hs
  obtain ⟨y, ν, hw, -⟩ := h.exists_last Γ hu hx ha
  rw [show s - 1 = n - 3 by omega] at hw
  set r := (T).coord n u with hr
  obtain ⟨w, hwdef⟩ : ∃ w, w = (T).vec n - (ω * r) • (T).vec (n - 3) + ν • (T).vec (n - 1) :=
    ⟨_, rfl⟩
  rw [← hwdef] at hw
  have hE : ∀ {k}, k < n → E k = (T).vec k := fun hk => extE_of_lt _ _ _ _ _ _ _ hk
  have hℓ : ∀ k, 1 ≤ k → lpow u k ∈ Γ.comp (k • x) := fun k hk => lpow_mem Γ.isGrading hx hk
  have htop : (T).vec (n - 1) ∈ Γ.comp ((n - 1) • x) := by
    have := hℓ (n - 1) (by omega)
    rwa [h.lpow_top, ha, one_pow, one_smul] at this
  have hpred : (T).vec (n - 2) ∈ Γ.comp ((n - 2) • x) := by
    have := hℓ (n - 2) (by omega)
    rwa [h.lpow_pred hu ha (h.pred hs)] at this
  have hne : ∀ {k}, 1 ≤ k → k < n → (T).vec k ≠ 0 := fun {k} hk hkn h0 => by
    have := congrArg ((T).coord k) h0
    rw [Table.coord_vec, ite_eq_left ⟨hk, hkn.le, rfl⟩, map_zero] at this
    exact one_ne_zero this
  -- the summand `g = w - e_n` lies in `Z^{n-3} ⊆ Z³`
  obtain ⟨g, hg⟩ : ∃ g, g = ν • (T).vec (n - 1) - (ω * r) • (T).vec (n - 3) := ⟨_, rfl⟩
  have hwg : w = (T).vec n + g := by rw [hwdef, hg]; abel
  have hmem : ∀ {k}, 1 ≤ k → k < n → (T).vec k ∈ leftPow K (T).Alg k := fun hk hkn => by
    rw [← hE hkn]; exact h.ext.mem hk
  have hg3 : g ∈ leftPow K (T).Alg (n - 3) := by
    rw [hg]
    exact sub_mem (Submodule.smul_mem _ _ (leftPow_anti (by omega) (by omega)
      (hmem (by omega) (by omega)))) (Submodule.smul_mem _ _ (hmem (by omega) (by omega)))
  have hww : w * w = ω • (T).vec (n - 2) := by
    rw [hwg, add_mul, mul_add, mul_add, h.ext.mul_f (leftPow_anti (by omega) (by omega) hg3),
      h.ext.f_mul (leftPow_anti (by omega) (by omega) hg3),
      h.ext.eq_zero hn le_rfl (h.ext.mul_mem (by omega) (by omega) (by omega) (by omega) hg3 hg3),
      h.ext.last_last, hE h.lt, hs, add_zero, add_zero, add_zero]
  have hw2 : w * lpow u 2 = (-(ω * r * (c (n - 3) 2 : K))) • (T).vec (n - 1) := by
    have e1 : lpow u 2 ∈ leftPow K (T).Alg 2 := lpow_mem_leftPow u (by omega)
    have e2 := h.lpow_sub_mem u (k := 2) le_rfl (by omega)
    rw [ha, one_pow, one_smul] at e2
    have e3 : (T).vec (n - 3) * lpow u 2 = (c (n - 3) 2 : K) • (T).vec (n - 1) := by
      have e4 := h.ext.eq_zero hn le_rfl (h.ext.mul_mem (by omega) (by omega) (by omega)
        (by omega : n ≤ n - 3 + (2 + 1)) (hmem (by omega : 1 ≤ n - 3) (by omega)) e2)
      rw [mul_sub, sub_eq_zero] at e4
      rw [e4, ext_mul _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
        show n - 3 + 2 = n - 1 by omega]
    have e5 : (T).vec (n - 1) * lpow u 2 = 0 :=
      h.ext.eq_zero hn le_rfl (h.ext.mul_mem (by omega) (by omega) (by omega) (by omega)
        (hmem (by omega) (by omega)) e1)
    rw [hwg, add_mul, h.last_mul e1, mul_eq_zero_of_right _ hl2, zero_smul, zero_add, hg, sub_mul,
      smul_mul_assoc, smul_mul_assoc, e5, smul_zero, zero_sub, e3, smul_smul, neg_smul]
  have h1 : y + y = (n - 2) • x := by
    refine Γ.isGrading.degree_unique (hne (by omega) (by omega) : (T).vec (n - 2) ≠ 0) ?_ hpred
    have := Γ.isGrading.mul_mem hw hw
    rw [hww] at this
    exact (Submodule.smul_mem_iff _ hω).1 this
  have h2 : y + 2 • x = (n - 1) • x := by
    refine Γ.isGrading.degree_unique (hne (by omega) (by omega) : (T).vec (n - 1) ≠ 0) ?_ htop
    have := Γ.isGrading.mul_mem hw (hℓ 2 (by omega))
    rw [hw2] at this
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.2 (mul_ne_zero h0 hc))).1 this
  have hyx : y = x := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 1 + 2 by omega, add_nsmul _ (m + 1) 2] at h2
    have h3 := add_right_cancel h2
    rw [show m + 4 - 2 = m + 1 + 1 by omega, add_nsmul, ← h3, one_nsmul] at h1
    exact add_left_cancel h1
  have hw1 : (T).coord 1 w = 0 := by
    rw [hwdef, map_add, map_sub, map_smul, map_smul, Table.coord_vec, Table.coord_vec,
      Table.coord_vec, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have hwn : (T).coord n w = 1 := by
    rw [hwdef, map_add, map_sub, map_smul, map_smul, Table.coord_vec, Table.coord_vec,
      Table.coord_vec, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  -- pass to the component of `u - r w` of parity `p`
  have hu' : u - r • w ∈ Γ.comp x := sub_mem hx (Submodule.smul_mem _ _ (hyx ▸ hw))
  have hc1 : ∀ z : (T).Alg, (T).coord 1 (h.super.component (p 1) z) = (T).coord 1 z ∧
      (T).coord n (h.super.component (p 1) z) = (T).coord n z := by
    intro z
    refine h.super.isGradedSubspace_top.induction
      (p := fun z => (T).coord 1 (h.super.component (p 1) z) = (T).coord 1 z ∧
        (T).coord n (h.super.component (p 1) z) = (T).coord n z) (fun i v _ hv => ?_)
      (by simp) (fun a b ha hb => by simp only [map_add, ha.1, hb.1, ha.2, hb.2, true_and]) z
      Submodule.mem_top
    by_cases hi : i = p 1
    · subst hi; rw [h.super.component_of_mem hv]; exact ⟨rfl, rfl⟩
    · rw [h.super.component_of_mem_ne hv hi, h.coord_eq_zero hv le_rfl (by omega) (Ne.symm hi),
        h.coord_last_eq_zero hv (by rw [hq]; exact Ne.symm hi), map_zero, map_zero]
      exact ⟨rfl, rfl⟩
  refine ⟨x, h.super.component (p 1) (u - r • w), h.super.component_mem _ _,
    (h.super.isGradedSubspace_iff _).1 (Γ.parity x) _ hu' _, ?_, fun _ => ?_⟩
  · rw [(hc1 _).1, map_sub, map_smul, hw1, ha, smul_zero, sub_zero]
  · rw [(hc1 _).2, map_sub, map_smul, hwn, smul_eq_mul, mul_one, sub_self, mul_zero]

theorem exists_normal (h : Adm K n c p q l₁ l₂ ω s) (Γ : Grading (T).parity G) :
    ∃ φ ∈ superAut (T).parity, ∃ x y : G, (∀ k, 1 ≤ k → k < n → φ ((T).vec k) ∈ Γ.comp (k • x)) ∧
      φ ((T).vec n) ∈ Γ.comp y := by
  obtain ⟨x, u, hu, hx, ha, hD⟩ := h.exists_head Γ
  obtain ⟨y, ν, hy, hν⟩ := h.exists_last Γ hu hx ha
  obtain ⟨φ, hφ, h1, h2⟩ := h.exists_aut hu ha hD hν
  refine ⟨φ, hφ, x, y, fun k hk hkn => ?_, ?_⟩
  · rw [h1 k hk hkn]
    exact lpow_mem Γ.isGrading hx hk
  · rw [h2]
    rcases h.idx with hs | ⟨hs, -⟩
    · rwa [show s - 1 = n - 2 by omega] at hy
    · rw [hD hs, zero_smul, sub_zero] at hy ⊢
      exact hy

end Adm

end General

/-- Theorem (gs:thm:normal): for every grading `Γ` of a filiform Zinbiel superalgebra `Z` by an
abelian group `G` there are `φ ∈ Aut(Z)` and `x, y ∈ G` with `φ(e_k) ∈ A_{kx}` for `1 ≤ k ≤ N` and
`φ(e_n) ∈ A_y`; hence `Γ` is equivalent to the diagonal grading `φ⁻¹(Γ)`, in which `deg e_k = kx`
(`k ≤ N`) and `deg e_n = y`. -/
theorem exists_normal_form [CharZero K] (hn : 5 ≤ n) {r : FilName K} (hr : r ∈ FilName.list K n)
    {G : Type*} [AddCommGroup G] (Γ : Grading (r.table n).parity G) :
    ∃ (φ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg) (hφ : φ ∈ superAut (r.table n).parity) (x y : G),
      (∀ k, 1 ≤ k → k ≤ n - 1 → φ ((r.table n).vec k) ∈ Γ.comp (k • x)) ∧
      φ ((r.table n).vec n) ∈ Γ.comp y ∧ Γ.Equivalent (Γ.pullback φ hφ) ∧
      (Γ.pullback φ hφ).IsDiagonal (r.table n).e ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → (r.table n).vec k ∈ (Γ.pullback φ hφ).comp (k • x)) ∧
      (r.table n).vec n ∈ (Γ.pullback φ hφ).comp y := by
  have h := adm hn hr
  have hT := r.table_eq n
  generalize r.table n = T at hT Γ ⊢
  subst hT
  obtain ⟨φ, hφ, x, y, h1, h2⟩ := h.exists_normal Γ
  refine ⟨φ, hφ, x, y, fun k hk hkn => h1 k hk (by omega), h2, Γ.equivalent_pullback φ hφ,
    fun i => ?_, fun k hk hkn => h1 k hk (by omega), h2⟩
  rw [← Table.vec_succ]
  by_cases hi : (i : ℕ) + 1 = n
  · rw [hi]; exact ⟨y, h2⟩
  · exact ⟨_, h1 _ (by omega) (by omega)⟩

end SFil

end ZinbielGradings
