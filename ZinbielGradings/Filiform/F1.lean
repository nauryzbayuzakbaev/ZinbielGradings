import ZinbielGradings.Filiform.Normal

/-!
# Gradings of the filiform Zinbiel algebra `F_1^n` (Section 3)

The classification (g:lem:F1hom), (g:thm:F1).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace F1

open BasisPartition Fil

variable (K : Type*) [Field K] (n : ℕ)

theorem compat {G : Type*} [AddCommGroup G] (x y : G) : Compat n (0 : K) 0 x y :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- The grading `A_d` of (g:thm:F1): the `ℤ_d × ℤ`-grading with `deg e_k = (k̄, 0)` for
`k ≤ n - 1` and `deg e_n = (0, 1)`. For `d = 0` this is the `ℤ²`-grading `A_0`. -/
noncomputable def gradingA (d : ℕ) : Grading (F1 K n).parity (ZMod d × ℤ) :=
  Fil.grading (1, 0) (0, 1) (compat K n _ _)

/-- The grading `B_k` of (g:thm:F1): the `ℤ`-grading with `deg e_j = j` for `j ≤ n - 1` and
`deg e_n = k`. -/
noncomputable def gradingB (k : ℕ) : Grading (F1 K n).parity ℤ :=
  Fil.grading 1 (k : ℤ) (compat K n _ _)

/-- The grading `C_{d,k}` of (g:thm:F1): the `ℤ_d`-grading with `deg e_j = j̄` for `j ≤ n - 1` and
`deg e_n = k̄`. -/
noncomputable def gradingC (d k : ℕ) : Grading (F1 K n).parity (ZMod d) :=
  Fil.grading 1 (k : ZMod d) (compat K n _ _)

variable {n} in
/-- The list of (g:thm:F1): `A_d` for `0 ≤ d ≤ n - 2`, `B_{k+1}` for `0 ≤ k ≤ n - 2`, and
`C_{d+1,k+1}` for `0 ≤ d ≤ n - 3`, `0 ≤ k ≤ d`. -/
inductive Index (n : ℕ) : Type
  | A (d : Fin (n - 1)) : Index n
  | B (k : Fin (n - 1)) : Index n
  | C (d : Fin (n - 2)) (k : Fin ((d : ℕ) + 1)) : Index n

variable {n}

/-- The grading group of a member of the list. -/
def Index.Group : Index n → Type
  | .A d => ZMod d × ℤ
  | .B _ => ℤ
  | .C d _ => ZMod ((d : ℕ) + 1)

instance : (i : Index n) → AddCommGroup i.Group
  | .A d => inferInstanceAs (AddCommGroup (ZMod d × ℤ))
  | .B _ => inferInstanceAs (AddCommGroup ℤ)
  | .C d _ => inferInstanceAs (AddCommGroup (ZMod ((d : ℕ) + 1)))

/-- The gradings of the list of (g:thm:F1). -/
noncomputable def Index.grading : (i : Index n) → Grading (F1 K n).parity i.Group
  | .A d => gradingA K n d
  | .B k => gradingB K n ((k : ℕ) + 1)
  | .C d k => gradingC K n ((d : ℕ) + 1) ((k : ℕ) + 1)

variable {K}

/-! ### The codes of the partitions -/

theorem addOrderOf_one (d : ℕ) : addOrderOf (1 : ZMod d) = d := ZMod.addOrderOf_one d

theorem hasCode_A {d : ℕ} (hd : d ≤ n - 2) :
    HasCode n ((1, 0) : ZMod d × ℤ) (0, 1) d none := by
  refine .of_none hd (fun i j _ _ _ _ => ?_) fun i _ _ h => ?_
  · simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq, and_true]
    exact natCast_chain d i j
  · simpa using congrArg Prod.snd h

theorem hasCode_B {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : HasCode n (1 : ℤ) (k : ℤ) 0 (some k) :=
  hasCode_zmod (d := 0) (Nat.zero_le _) hk hkn (by simp)

/-- The code of a member of the list. -/
def Index.code : Index n → ℕ × Option ℕ
  | .A d => (d, none)
  | .B k => (0, some ((k : ℕ) + 1))
  | .C d k => ((d : ℕ) + 1, some ((k : ℕ) + 1))

theorem Index.coded (i : Index n) : Coded (i.grading K) i.code.1 i.code.2 := by
  rcases i with d | k | ⟨d, k⟩
  · exact coded_grading (compat K n _ _) (hasCode_A (by omega))
  · exact coded_grading (compat K n _ _) (hasCode_B (by omega) (by omega))
  · exact coded_grading (compat K n _ _) (hasCode_zmod (by omega) (by omega) (by omega)
      (by omega))

theorem Index.code_injective : Function.Injective (Index.code (n := n)) := by
  rintro (d | k | ⟨d, k⟩) (d' | k' | ⟨d', k'⟩) h <;>
    simp only [Index.code, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, and_true,
      Nat.add_right_cancel_iff] at h
  · rw [Fin.ext h]
  · rw [Fin.ext h.2]
  · exact h.1.elim
  · exact h.1.elim
  · obtain ⟨h1, h2⟩ := h
    obtain rfl := Fin.ext h1
    rw [Fin.ext h2]

theorem exists_code_eq {G : Type*} [AddCommGroup G] {x y : G} {d : ℕ} {o : Option ℕ}
    (h : HasCode n x y d o) (hn : 2 ≤ n) : ∃ i : Index n, i.code = (d, o) := by
  have hd := h.d_le
  rcases o with _ | k
  · exact ⟨.A ⟨d, by omega⟩, rfl⟩
  · obtain ⟨hk, hkn, hkd⟩ := h.bound k rfl
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · refine ⟨.B ⟨k - 1, by omega⟩, ?_⟩
      simp only [Index.code, Nat.sub_add_cancel hk]
    · refine ⟨.C ⟨d - 1, by omega⟩ ⟨k - 1, ?_⟩, ?_⟩
      · have := hkd (by omega)
        simp only
        omega
      · simp only [Index.code, Nat.sub_add_cancel hk, Nat.sub_add_cancel hd0]

/-! ### The homogeneous subspaces -/

/-- (g:thm:F1), `A_0` and `A_d`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has the degree `(r̄, 0)`. -/
theorem gradingA_comp {d r : ℕ} (hd : d ≤ n - 2) (hr : 1 ≤ r) (hrn : r ≤ n - 1)
    (hrd : d ≠ 0 → r ≤ d) : (gradingA K n d).comp ((r : ZMod d), 0) =
      Submodule.span K ((F1 K n).vec '' resClass (n - 1) d r) := by
  refine (hasDegrees_grading _).comp_class (hasCode_A hd) hr hrn hrd (by simp) ?_
  simp

/-- (g:thm:F1), `A_0` and `A_d`: `⟨e_n⟩` has the degree `(0, 1)`. -/
theorem gradingA_comp_last (d : ℕ) :
    (gradingA K n d).comp (0, 1) = Submodule.span K {(F1 K n).vec n} := by
  refine (hasDegrees_grading _).comp_last fun k _ _ h => ?_
  simpa using congrArg Prod.snd h

/-- (g:thm:F1), `B_k`: `⟨e_j⟩` has the degree `j`, `j ≠ k`. -/
theorem gradingB_comp {k j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 1) (hjk : j ≠ k) :
    (gradingB K n k).comp (j : ℤ) = Submodule.span K {(F1 K n).vec j} := by
  by_cases hk : 1 ≤ k ∧ k ≤ n - 1
  · refine ((hasDegrees_grading _).comp_class (hasCode_B hk.1 hk.2) hj hjn (by simp)
      (by simpa using hjk) (nsmul_one j).symm).trans ?_
    rw [resClass_zero hj hjn, Set.image_singleton]
    rfl
  · refine ((hasDegrees_grading _).comp_class (o := none) (d := 0) ?_ hj hjn (by simp)
      (by simp) (nsmul_one j).symm).trans ?_
    · refine .of_none (Nat.zero_le _) (fun i j _ _ _ _ => natCast_chain 0 i j) fun i hi hin h => ?_
      rw [nsmul_one, Nat.cast_inj] at h
      omega
    · rw [resClass_zero hj hjn, Set.image_singleton]
      rfl

/-- (g:thm:F1), `B_k`: `⟨e_k, e_n⟩` has the degree `k`. -/
theorem gradingB_comp_self {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (gradingB K n k).comp (k : ℤ) = Submodule.span K {(F1 K n).vec k, (F1 K n).vec n} := by
  refine ((hasDegrees_grading _).comp_class_self (hasCode_B hk hkn) (nsmul_one k).symm).trans ?_
  rw [resClass_zero hk hkn, Set.image_pair, Set.pair_comm]
  rfl

/-- (g:thm:F1), `C_{d,k}`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has the degree `r̄`, `r ≠ k`. -/
theorem gradingC_comp {d k r : ℕ} (hd : d ≤ n - 2) (hk : 1 ≤ k) (hkd : k ≤ d) (hr : 1 ≤ r)
    (hrd : r ≤ d) (hrk : r ≠ k) : (gradingC K n d k).comp (r : ZMod d) =
      Submodule.span K ((F1 K n).vec '' resClass (n - 1) d r) := by
  exact (hasDegrees_grading _).comp_class (hasCode_zmod hd hk (by omega) fun _ => hkd) hr
    (by omega) (fun _ => hrd) (by simpa using hrk) (nsmul_one r).symm

/-- (g:thm:F1), `C_{d,k}`: `⟨e_k, e_{k+d}, …, e_{k+m_k d}, e_n⟩` has the degree `k̄`. -/
theorem gradingC_comp_self {d k : ℕ} (hd : d ≤ n - 2) (hk : 1 ≤ k) (hkd : k ≤ d) :
    (gradingC K n d k).comp (k : ZMod d) =
      Submodule.span K ((F1 K n).vec '' insert n (resClass (n - 1) d k)) := by
  exact (hasDegrees_grading _).comp_class_self (hasCode_zmod hd hk (by omega) fun _ => hkd)
    (nsmul_one k).symm

/-- (g:thm:F1), the dimensions of the classes: for `n - 1 = m d + p`, `0 ≤ p ≤ d - 1`, the subspace
`⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has dimension `m + 1` if `r ≤ p` and `m` if `r > p`. -/
theorem finrank_resClass {d r : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hr : 1 ≤ r) (hrd : r ≤ d) :
    finrank K (Submodule.span K ((F1 K n).vec '' resClass (n - 1) d r)) =
      if r ≤ (n - 1) % d then (n - 1) / d + 1 else (n - 1) / d := by
  have hle : ∀ t : Fin (classLen (n - 1) d r + 1), r + (t : ℕ) * d ≤ n - 1 := fun t =>
    (le_classLen_iff hd hr hrd (by omega)).1 (Nat.lt_succ_iff.1 t.isLt)
  have hspan : (F1 K n).vec '' resClass (n - 1) d r =
      Set.range fun t : Fin (classLen (n - 1) d r + 1) =>
        (F1 K n).e ⟨r + (t : ℕ) * d - 1, by have := hle t; omega⟩ := by
    rw [resClass, Set.image_image]
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h : r + t * d ≤ n - 1 := hle ⟨t, Nat.lt_succ_iff.2 ht⟩
      refine ⟨⟨t, Nat.lt_succ_iff.2 ht⟩, ?_⟩
      change (F1 K n).e ⟨r + t * d - 1, by omega⟩ = (F1 K n).vec (r + t * d)
      exact ((F1 K n).vec_eq_e (by omega) (by omega)).symm
    · rintro ⟨t, rfl⟩
      exact ⟨t, Nat.lt_succ_iff.1 t.isLt, (F1 K n).vec_eq_e (by omega)
        (by have := hle t; omega)⟩
  have hli : LinearIndependent K fun t : Fin (classLen (n - 1) d r + 1) =>
      (F1 K n).e ⟨r + (t : ℕ) * d - 1, by have := hle t; omega⟩ := by
    refine (F1 K n).e.linearIndependent.comp
      (fun t : Fin (classLen (n - 1) d r + 1) =>
        (⟨r + (t : ℕ) * d - 1, by have := hle t; omega⟩ : Fin n)) fun s t h => ?_
    have h1 := Fin.ext_iff.1 h
    simp only at h1
    have h2 : (s : ℕ) * d = t * d := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd h2)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin, classLen]
  have := Nat.div_pos (by omega : d ≤ n - 1) hd
  split_ifs <;> omega

/-- (g:thm:F1): `C_{1,1}` is the trivial grading. -/
theorem gradingC_one : (gradingC K n 1 1).comp 0 = ⊤ := by
  exact (hasDegrees_grading _).comp_eq_top _

/-! ### Classification -/

/-- Lemma (g:lem:F1hom): if `e_1` and `e_n` are homogeneous, the grading is equivalent to one of the
gradings of (g:thm:F1). -/
theorem equivalent_of_homogeneous [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F1 K n).parity G) {x y : G} (hx : (F1 K n).vec 1 ∈ Γ.comp x)
    (hy : (F1 K n).vec n ∈ Γ.comp y) : ∃ i : Index n, Γ.Equivalent (i.grading K) := by
  obtain ⟨d, o, hc⟩ := exists_code n x y
  obtain ⟨i, hi⟩ := exists_code_eq hc (by omega)
  refine ⟨i, (Coded.equivalent_iff hn isF1 ⟨x, y, hasDegrees_of_homogeneous hn hx hy, hc⟩
    i.coded).2 ?_⟩
  rw [hi]
  exact ⟨rfl, rfl⟩

/-- Theorem (g:thm:F1): every grading of `F_1^n` by an abelian group is equivalent to exactly one of
the gradings `A_0`, `A_d`, `B_k`, `C_{d,k}`. -/
theorem gradings_classification [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F1 K n).parity G) : ∃! i : Index n, Γ.Equivalent (i.grading K) := by
  obtain ⟨Γ', x, y, hΓ, hx, hy⟩ := exists_homogeneous hn isF1 Γ
  obtain ⟨i, hi⟩ := equivalent_of_homogeneous hn Γ' hx hy
  refine ⟨i, hΓ.trans hi, fun j hj => Index.code_injective (Prod.ext_iff.2 ?_)⟩
  exact (Coded.equivalent_iff hn isF1 j.coded i.coded).1 (hj.symm.trans (hΓ.trans hi))

/-- Theorem (g:thm:F1): the list consists of `(n-1)(n+2)/2` gradings. -/
theorem card_index (hn : 4 ≤ n) : Nat.card (Index n) = (n - 1) * (n + 2) / 2 := by
  let e : Index n ≃ Fin (n - 1) ⊕ Fin (n - 1) ⊕ (d : Fin (n - 2)) × Fin ((d : ℕ) + 1) :=
    { toFun := fun
        | .A d => .inl d
        | .B k => .inr (.inl k)
        | .C d k => .inr (.inr ⟨d, k⟩)
      invFun := fun
        | .inl d => .A d
        | .inr (.inl k) => .B k
        | .inr (.inr ⟨d, k⟩) => .C d k
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => d + 1) (n - 2)]
  have h := Finset.sum_range_id_mul_two (n - 1)
  rw [show n - 1 = n - 2 + 1 by omega, Finset.sum_range_succ', Nat.add_zero] at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at h ⊢
  rw [eq_comm, Nat.div_eq_iff_eq_mul_left two_pos]
  · rw [show (k + 1) * (k + 2 + 2) = (k + 1) * 2 + (k + 1) * 2 + (k + 1) * k by ring, ← h]
    ring
  · rw [show (k + 1) * (k + 2 + 2) = 2 * (2 * (k + 1)) + (k + 1) * k by ring]
    exact (dvd_mul_right _ _).add (h ▸ dvd_mul_left _ _)

/-- Every grading of `F_1^n` is the eigenspace decomposition of a conjugate of some `t_{a,b}`
(proof of g:prop:cyclicF3 for the algebra `F_1^n`). -/
theorem exists_t_of_code [CharZero K] [IsAlgClosed K] {G : Type*} [AddCommGroup G] {x y : G}
    {d : ℕ} {o : Option ℕ} (h : HasCode n x y d o) :
    ∃ a b : Kˣ, HasCode n (Additive.ofMul a) (Additive.ofMul b) d o := by
  obtain ⟨a, ha⟩ := exists_addOrderOf K d
  rcases o with _ | k
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨a, 1, hasCode_none h.d_le ha fun i hi _ h => ?_⟩
      exact (addOrderOf_eq_zero_iff'.1 ha) i hi h
    · refine ⟨a, Units.mk0 2 two_ne_zero, hasCode_none h.d_le ha fun i _ _ h => ?_⟩
      have h2 : d • i • Additive.ofMul a = 0 := by
        rw [← ha, nsmul_left_comm, addOrderOf_nsmul_eq_zero, smul_zero]
      rw [h] at h2
      have h3 : (2 : K) ^ d = 2 ^ 0 := by
        have := congrArg (fun u : Additive Kˣ => (u.toMul : K)) h2
        simpa using this
      have := two_pow_inj h3
      omega
  · obtain ⟨hk, hkn, hkd⟩ := h.bound k rfl
    exact ⟨a, a ^ k, hasCode_some h.d_le ha hk hkn hkd rfl⟩

theorem exists_eigen [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F1 K n).parity G) : ∃ Γ' : Grading (F1 K n).parity G, Γ.Equivalent Γ' ∧
      ∃ φ ∈ F1.torus K n, Γ'.IsEigenDecomposition {φ} := by
  obtain ⟨Γ', x, y, hΓ, hx, hy⟩ := exists_homogeneous hn isF1 Γ
  obtain ⟨d, o, hc⟩ := exists_code n x y
  obtain ⟨a, b, hab⟩ := exists_t_of_code (K := K) hc
  obtain ⟨φ, hφ⟩ := F1.exists_t hn a.ne_zero b.ne_zero
  exact ⟨Γ', hΓ, φ, ⟨(a, b), trivial, hφ⟩,
    Coded.isEigenDecomposition ⟨x, y, hasDegrees_of_homogeneous hn hx hy, hc⟩ hφ hab⟩

/-- Theorem (g:thm:F1): all gradings of `F_1^n` are toral. -/
theorem isToral [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F1 K n).parity G) : Γ.IsToral := by
  obtain ⟨Γ', hΓ, φ, hφ, h⟩ := exists_eigen hn Γ
  exact .of_equivalent hΓ ⟨_, F1.isTorus hn, {φ}, by simpa using hφ, h⟩

/-- All gradings of `F_1^n` are cyclic (before g:lem:F1hom). -/
theorem isCyclic [CharZero K] [IsAlgClosed K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F1 K n).parity G) : Γ.IsCyclic := by
  obtain ⟨Γ', hΓ, φ, hφ, h⟩ := exists_eigen hn Γ
  exact .of_equivalent hΓ (isCyclic_of_isEigenDecomposition h)

end F1

end ZinbielGradings
