import ZinbielGradings.Filiform.Normal

/-!
# Gradings of the filiform Zinbiel algebra `F_2^n` (Section 3)

The classification (g:lem:F2hom), (g:thm:F2).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace F2

open BasisPartition Fil

variable (K : Type*) [Field K] {n : ℕ}

theorem compat (hn : 4 ≤ n) (d : ℕ) :
    Compat n (1 : K) 0 (1 : ZMod d) ((n - 2 : ℕ) : ZMod d) := by
  refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
  rw [nsmul_one, ← Nat.cast_add_one]
  congr 1
  omega

/-- The gradings of (g:thm:F2): the `ℤ_d`-grading with `deg e_k = k̄` for `k ≤ n - 1` and
`deg e_n = \overline{n-2}`. For `d = 0` this is the `ℤ`-grading `A`, for `1 ≤ d ≤ n - 2` it is
`B_d`. -/
noncomputable def grading (hn : 4 ≤ n) (d : ℕ) : Grading (F2 K n).parity (ZMod d) :=
  Fil.grading 1 ((n - 2 : ℕ) : ZMod d) (compat K hn d)

variable {K}

/-! ### The class of `e_n` and the codes of the partitions -/

/-- The number `r ∈ {1, …, d}` with `r ≡ n - 2 (mod d)` (g:thm:F2). -/
def lastClass (n d : ℕ) : ℕ := (n - 3) % d + 1

/-- (g:thm:F2): `r` is determined by `1 ≤ r ≤ d`, `r ≡ n - 2 (mod d)`. -/
theorem eq_lastClass_iff (hn : 4 ≤ n) {d r : ℕ} (hd : 1 ≤ d) :
    r = lastClass n d ↔ 1 ≤ r ∧ r ≤ d ∧ r ≡ n - 2 [MOD d] := by
  have hmod := Nat.mod_lt (n - 3) (by omega : d > 0)
  have hc : lastClass n d ≡ n - 2 [MOD d] := by
    have := (Nat.mod_modEq (n - 3) d).add_right 1
    rwa [show n - 3 + 1 = n - 2 by omega] at this
  constructor
  · rintro rfl
    exact ⟨Nat.succ_pos _, hmod, hc⟩
  · rintro ⟨h1, h2, h3⟩
    exact rep_unique h1 h2 (Nat.succ_pos _) hmod (h3.trans hc.symm)

/-- (g:thm:F2): the number `r` in terms of `p`, where `n - 1 = m d + p`, `0 ≤ p ≤ d - 1`. -/
theorem lastClass_eq (hn : 4 ≤ n) {d : ℕ} (hd : 1 ≤ d) :
    (2 ≤ (n - 1) % d → lastClass n d = (n - 1) % d - 1) ∧
    ((n - 1) % d = 1 → lastClass n d = d) ∧
    ((n - 1) % d = 0 → 2 ≤ d → lastClass n d = d - 1) ∧ (d = 1 → lastClass n d = 1) := by
  have hmod := Nat.mod_lt (n - 1) (by omega : d > 0)
  have hp : (n - 1) % d ≡ n - 1 [MOD d] := Nat.mod_modEq _ _
  have key : ∀ r, 1 ≤ r → r ≤ d → r + 1 ≡ n - 1 [MOD d] → lastClass n d = r := by
    intro r h1 h2 h3
    refine ((eq_lastClass_iff hn hd).2 ⟨h1, h2, ?_⟩).symm
    refine Nat.ModEq.add_right_cancel' 1 ?_
    rwa [show n - 2 + 1 = n - 1 by omega]
  refine ⟨fun h => ?_, fun h => ?_, fun h hd2 => ?_, fun h => ?_⟩
  · refine key _ (by omega) (by omega) ?_
    rwa [show (n - 1) % d - 1 + 1 = (n - 1) % d by omega]
  · refine key _ hd le_rfl ?_
    rw [h] at hp
    exact (show d + 1 ≡ 1 [MOD d] by simp [Nat.ModEq]).trans hp
  · refine key _ (by omega) (by omega) ?_
    rw [h] at hp
    rw [show d - 1 + 1 = d by omega]
    exact (show d ≡ 0 [MOD d] by simp [Nat.ModEq]).trans hp
  · subst h
    exact key _ le_rfl le_rfl (Nat.modEq_one)

/-- The code of the grading number `d` of (g:thm:F2). -/
def code (n d : ℕ) : Option ℕ := some (if d = 0 then n - 2 else lastClass n d)

theorem hasCode (hn : 4 ≤ n) {G : Type*} [AddCommGroup G] {x : G} {d : ℕ} (hd : d ≤ n - 2)
    (hx : addOrderOf x = d) : HasCode n x ((n - 2) • x) d (code n d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [code, ite_eq_left rfl]
    exact hasCode_some hd hx (by omega) (by omega) (by simp) rfl
  · obtain ⟨h1, h2, h3⟩ := (eq_lastClass_iff hn hd0).1 rfl
    rw [code, ite_eq_right hd0.ne']
    exact hasCode_some hd hx h1 (by omega) (fun _ => h2) ((chain_of_order hx _ _).2 h3.symm)

theorem hasCode_grading (hn : 4 ≤ n) {d : ℕ} (hd : d ≤ n - 2) :
    HasCode n (1 : ZMod d) ((n - 2 : ℕ) : ZMod d) d (code n d) := by
  have := hasCode hn hd (ZMod.addOrderOf_one d)
  rwa [nsmul_one] at this

theorem coded_grading (hn : 4 ≤ n) {d : ℕ} (hd : d ≤ n - 2) :
    Coded (grading K hn d) d (code n d) :=
  Fil.coded_grading (compat K hn d) (hasCode_grading hn hd)

/-! ### The homogeneous subspaces -/

/-- (g:thm:F2), `A`: `⟨e_k⟩` has the degree `k`, `k ≠ n - 2`. -/
theorem grading_zero_comp (hn : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (hk2 : k ≠ n - 2) : (grading K hn 0).comp (k : ℤ) = Submodule.span K {(F2 K n).vec k} := by
  refine ((hasDegrees_grading (compat K hn 0)).comp_class (hasCode_grading hn (Nat.zero_le _)) hk
    hkn (by simp) (by simpa [code] using hk2) (nsmul_one k).symm).trans ?_
  rw [resClass_zero hk hkn, Set.image_singleton]
  rfl

/-- (g:thm:F2), `A`: `⟨e_{n-2}, e_n⟩` has the degree `n - 2`. -/
theorem grading_zero_comp_self (hn : 4 ≤ n) : (grading K hn 0).comp ((n - 2 : ℕ) : ℤ) =
    Submodule.span K {(F2 K n).vec (n - 2), (F2 K n).vec n} := by
  refine ((hasDegrees_grading (compat K hn 0)).comp_class_self
    (hasCode_grading hn (Nat.zero_le _)) (nsmul_one (n - 2)).symm).trans ?_
  rw [ite_eq_left rfl, resClass_zero (by omega) (by omega), Set.image_pair, Set.pair_comm]
  rfl

/-- (g:thm:F2), `B_d`: `⟨e_k, e_{k+d}, …, e_{k+m_k d}⟩` has the degree `k̄`, `k ≠ r`. -/
theorem grading_comp (hn : 4 ≤ n) {d k : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hk : 1 ≤ k)
    (hkd : k ≤ d) (hkr : k ≠ lastClass n d) : (grading K hn d).comp (k : ZMod d) =
      Submodule.span K ((F2 K n).vec '' resClass (n - 1) d k) := by
  exact (hasDegrees_grading (compat K hn d)).comp_class (hasCode_grading hn hdn) hk (by omega)
    (fun _ => hkd) (by simpa [code, show d ≠ 0 by omega] using hkr) (nsmul_one k).symm

/-- (g:thm:F2), `B_d`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}, e_n⟩` has the degree `r̄`. -/
theorem grading_comp_self (hn : 4 ≤ n) {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - 2) :
    (grading K hn d).comp (lastClass n d : ZMod d) =
      Submodule.span K ((F2 K n).vec '' insert n (resClass (n - 1) d (lastClass n d))) := by
  have h := hasCode_grading hn hdn
  rw [code, ite_eq_right (by omega)] at h
  exact (hasDegrees_grading (compat K hn d)).comp_class_self h (nsmul_one _).symm

/-- (g:thm:F2): `B_1` is the trivial grading. -/
theorem grading_one (hn : 4 ≤ n) : (grading K hn 1).comp 0 = ⊤ := by
  exact (hasDegrees_grading (compat K hn 1)).comp_eq_top _

/-! ### Classification -/

/-- Lemma (g:lem:F2hom): if `e_1 ∈ A_x` and `e_n ∈ A_y`, then `y = (n-2) x` and the grading is
equivalent to one of the gradings of (g:thm:F2). -/
theorem equivalent_of_homogeneous [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F2 K n).parity G) {x y : G} (hx : (F2 K n).vec 1 ∈ Γ.comp x)
    (hy : (F2 K n).vec n ∈ Γ.comp y) :
    y = (n - 2) • x ∧ ∃ d : Fin (n - 1), Γ.Equivalent (grading K hn d) := by
  have hyx : y = (n - 2) • x := by
    have := (compat_of_homogeneous hn Γ hx hy).1 one_ne_zero
    rw [show n - 1 = n - 2 + 1 by omega, succ_nsmul] at this
    exact add_right_cancel this
  refine ⟨hyx, ?_⟩
  obtain ⟨d, o, hc⟩ := exists_code n x y
  have hd := hc.d_le
  refine ⟨⟨d, by omega⟩, (Coded.equivalent_iff hn isF2
    ⟨x, y, hasDegrees_of_homogeneous hn hx hy, hc⟩ (coded_grading hn hd)).2 ⟨rfl, ?_⟩⟩
  have hz := ZMod.addOrderOf_one d
  subst hyx
  have h1 := hasCode_transfer (by omega) (by omega) hc hz
  exact (h1.unique (hasCode hn hd hz) fun i j _ _ _ _ => Iff.rfl).2

/-- Theorem (g:thm:F2): every grading of `F_2^n` by an abelian group is equivalent to exactly one of
the `n - 1` gradings `A` (`d = 0`), `B_d` (`1 ≤ d ≤ n - 2`). -/
theorem gradings_classification [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F2 K n).parity G) : ∃! d : Fin (n - 1), Γ.Equivalent (grading K hn d) := by
  obtain ⟨Γ', x, y, hΓ, hx, hy⟩ := exists_homogeneous hn isF2 Γ
  obtain ⟨-, d, hd⟩ := equivalent_of_homogeneous hn Γ' hx hy
  refine ⟨d, hΓ.trans hd, fun d' hd' => Fin.ext ?_⟩
  exact ((Coded.equivalent_iff hn isF2 (coded_grading (K := K) hn (by omega))
    (coded_grading hn (by omega))).1 (hd'.symm.trans (hΓ.trans hd))).1

/-- Every grading of `F_2^n` is the eigenspace decomposition of a conjugate of some
`t_{a,a^{n-2}}`. -/
theorem exists_eigen [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F2 K n).parity G) : ∃ Γ' : Grading (F2 K n).parity G, Γ.Equivalent Γ' ∧
      ∃ φ ∈ F2.torus K n, Γ'.IsEigenDecomposition {φ} := by
  obtain ⟨Γ', x, y, hΓ, hx, hy⟩ := exists_homogeneous hn isF2 Γ
  obtain ⟨rfl, -⟩ := equivalent_of_homogeneous hn Γ' hx hy
  obtain ⟨d, o, hc⟩ := exists_code n x ((n - 2) • x)
  obtain ⟨a, ha⟩ := exists_addOrderOf K d
  obtain ⟨φ, hφ⟩ := F2.exists_t (K := K) hn a.ne_zero
  rw [← Units.val_pow_eq_pow_val] at hφ
  exact ⟨Γ', hΓ, φ, ⟨(a, a ^ (n - 2)), ⟨a, rfl⟩, hφ⟩, Coded.isEigenDecomposition
    ⟨x, _, hasDegrees_of_homogeneous hn hx hy, hc⟩ hφ
      (hasCode_transfer (by omega) (by omega) hc ha)⟩

/-- All gradings of `F_2^n` are toral (after g:lem:NTfil). -/
theorem isToral [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F2 K n).parity G) : Γ.IsToral := by
  obtain ⟨Γ', hΓ, φ, hφ, h⟩ := exists_eigen hn Γ
  exact .of_equivalent hΓ ⟨_, F2.isTorus hn, {φ}, by simpa using hφ, h⟩

/-- All gradings of `F_2^n` are cyclic (before g:lem:F2hom). -/
theorem isCyclic [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F2 K n).parity G) : Γ.IsCyclic := by
  obtain ⟨Γ', hΓ, φ, hφ, h⟩ := exists_eigen hn Γ
  exact .of_equivalent hΓ (isCyclic_of_isEigenDecomposition h)

end F2

end ZinbielGradings
