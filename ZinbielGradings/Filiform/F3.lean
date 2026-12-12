import ZinbielGradings.Filiform.Normal

/-!
# Gradings of the filiform Zinbiel algebra `F_3^n` (Section 3)

The classification (g:lem:F3hom), (g:thm:F3), the number of classes (g:cor:F3count), and the toral
and cyclic gradings (g:prop:cyclicF3).
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace F3

open BasisPartition Fil

variable (K : Type*) [Field K] {n : ℕ}

theorem compat_of {G : Type*} [AddCommGroup G] {x y : G} (h : 2 • y = (n - 1) • x) :
    Compat n (0 : K) 1 x y := ⟨fun h => absurd rfl h, fun _ => h⟩

theorem compatAeven (n d : ℕ) :
    2 • ((n - 1 : ℕ) : ZMod (2 * d)) = (n - 1) • (2 : ZMod (2 * d)) := by
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_comm _ _

/-- The grading `A_d` of (g:thm:F3) for even `n`: the `ℤ_{2d}`-grading with
`deg e_i = \overline{2i}` for `i ≤ n - 1`
and `deg e_n = \overline{n-1}`. For `d = 0` this is the `ℤ`-grading `A_0`. -/
noncomputable def gradingAeven (n d : ℕ) : Grading (F3 K n).parity (ZMod (2 * d)) :=
  Fil.grading 2 ((n - 1 : ℕ) : ZMod (2 * d)) (compat_of K (compatAeven n d))

theorem compatAodd (hn : Odd n) (d : ℕ) :
    2 • ((((n - 1) / 2 : ℕ) : ZMod d), (1 : ZMod 2)) = (n - 1) • ((1 : ZMod d), (0 : ZMod 2)) := by
  have h2 : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨q, rfl⟩ := hn
    omega
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_mk, smul_zero]
    rw [nsmul_one, nsmul_eq_mul, ← Nat.cast_mul, h2]
  · simp only [Prod.smul_mk, smul_zero]
    decide

/-- The grading `A_d` of (g:thm:F3) for odd `n`: the `ℤ_d × ℤ_2`-grading with `deg e_i = (ī, 0)` for
`i ≤ n - 1` and `deg e_n = (\overline{(n-1)/2}, 1)`. For `d = 0` this is the `ℤ × ℤ_2`-grading
`A_0`. -/
noncomputable def gradingAodd (hn : Odd n) (d : ℕ) : Grading (F3 K n).parity (ZMod d × ZMod 2) :=
  Fil.grading (1, 0) (((n - 1) / 2 : ℕ), 1) (compat_of K (compatAodd hn d))

theorem compatB {d k : ℕ} (h : 2 * k ≡ n - 1 [MOD d]) :
    2 • (k : ZMod d) = (n - 1) • (1 : ZMod d) := by
  rw [nsmul_one, nsmul_eq_mul, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

/-- The grading `B_{d,k}` of (g:thm:F3), `2k ≡ n - 1 (mod d)`: the `ℤ_d`-grading with `deg e_i = ī`
for `i ≤ n - 1` and `deg e_n = k̄`. -/
noncomputable def gradingB {d k : ℕ} (h : 2 * k ≡ n - 1 [MOD d]) :
    Grading (F3 K n).parity (ZMod d) :=
  Fil.grading 1 (k : ZMod d) (compat_of K (compatB h))

theorem compatC (n : ℕ) : 2 • (0 : ZMod (n - 1)) = (n - 1) • (1 : ZMod (n - 1)) := by
  rw [smul_zero, nsmul_one, ZMod.natCast_self]

/-- The grading `C` of (g:thm:F3): the `ℤ_{n-1}`-grading with `deg e_i = ī` for `i ≤ n - 1` and
`deg e_n = 0`. -/
noncomputable def gradingC (n : ℕ) : Grading (F3 K n).parity (ZMod (n - 1)) :=
  Fil.grading 1 0 (compat_of K (compatC n))

theorem compatD (hn : Odd n) : 2 • (((n - 1) / 2 : ℕ) : ℤ) = (n - 1) • (1 : ℤ) := by
  obtain ⟨q, rfl⟩ := hn
  simp only [nsmul_eq_mul, mul_one]
  norm_cast
  omega

/-- The grading `D` of (g:thm:F3) for odd `n`: the `ℤ`-grading with `deg e_i = i` for `i ≤ n - 1`
and `deg e_n = (n-1)/2`. -/
noncomputable def gradingD (hn : Odd n) : Grading (F3 K n).parity ℤ :=
  Fil.grading 1 (((n - 1) / 2 : ℕ) : ℤ) (compat_of K (compatD hn))

/-- The list of (g:thm:F3): `A_d` for `0 ≤ d ≤ n - 2` (in the form for even or odd `n`),
`B_{d+1,k+1}` for `0 ≤ d ≤ n - 3`, `0 ≤ k ≤ d`, `2(k+1) ≡ n - 1 (mod d+1)`, then `C`, and `D` for
odd `n`. -/
inductive Index (n : ℕ) : Type
  | Aeven (hn : Even n) (d : Fin (n - 1)) : Index n
  | Aodd (hn : Odd n) (d : Fin (n - 1)) : Index n
  | B (d : Fin (n - 2)) (k : Fin ((d : ℕ) + 1))
      (h : 2 * ((k : ℕ) + 1) ≡ n - 1 [MOD (d : ℕ) + 1]) : Index n
  | C : Index n
  | D (hn : Odd n) : Index n

/-- The grading group of a member of the list. -/
def Index.Group : Index n → Type
  | .Aeven _ d => ZMod (2 * (d : ℕ))
  | .Aodd _ d => ZMod d × ZMod 2
  | .B d _ _ => ZMod ((d : ℕ) + 1)
  | .C => ZMod (n - 1)
  | .D _ => ℤ

instance : (i : Index n) → AddCommGroup i.Group
  | .Aeven _ d => inferInstanceAs (AddCommGroup (ZMod (2 * (d : ℕ))))
  | .Aodd _ d => inferInstanceAs (AddCommGroup (ZMod d × ZMod 2))
  | .B d _ _ => inferInstanceAs (AddCommGroup (ZMod ((d : ℕ) + 1)))
  | .C => inferInstanceAs (AddCommGroup (ZMod (n - 1)))
  | .D _ => inferInstanceAs (AddCommGroup ℤ)

/-- The gradings of the list of (g:thm:F3). -/
noncomputable def Index.grading : (i : Index n) → Grading (F3 K n).parity i.Group
  | .Aeven _ d => gradingAeven K n d
  | .Aodd hn d => gradingAodd K hn d
  | .B _ _ h => gradingB K h
  | .C => gradingC K n
  | .D hn => gradingD K hn

/-! ### The codes of the partitions -/

theorem hasCode_Aeven (hn : Even n) (hn0 : 1 ≤ n) {d : ℕ} (hd : d ≤ n - 2) :
    HasCode n (2 : ZMod (2 * d)) ((n - 1 : ℕ) : ZMod (2 * d)) d none :=
  hasCode_double hn hn0 hd (ZMod.addOrderOf_one (2 * d)) (by simp) (by simp)

theorem hasCode_Aodd {d : ℕ} (hd : d ≤ n - 2) (a : ZMod d) :
    HasCode n ((1, 0) : ZMod d × ZMod 2) (a, 1) d none := by
  refine .of_none hd (fun i j _ _ _ _ => ?_) fun i _ _ h => ?_
  · simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq, and_true]
    exact natCast_chain d i j
  · simpa using congrArg Prod.snd h

theorem hasCode_C (hn : 2 ≤ n) : HasCode n (1 : ZMod (n - 1)) 0 0 (some (n - 1)) :=
  hasCode_order_pred hn (ZMod.addOrderOf_one _) rfl

theorem hasCode_D (hn : 3 ≤ n) :
    HasCode n (1 : ℤ) (((n - 1) / 2 : ℕ) : ℤ) 0 (some ((n - 1) / 2)) :=
  hasCode_zmod (d := 0) (Nat.zero_le _) (by omega) (by omega) (by simp)

/-- The code of a member of the list. -/
def Index.code : Index n → ℕ × Option ℕ
  | .Aeven _ d => (d, none)
  | .Aodd _ d => (d, none)
  | .B d k _ => ((d : ℕ) + 1, some ((k : ℕ) + 1))
  | .C => (0, some (n - 1))
  | .D _ => (0, some ((n - 1) / 2))

/-- The degrees of `e_1` and `e_n` in a member of the list. -/
def Index.degrees : (i : Index n) → i.Group × i.Group
  | .Aeven _ d => ((2 : ZMod (2 * (d : ℕ))), ((n - 1 : ℕ) : ZMod (2 * (d : ℕ))))
  | .Aodd _ d => (((1, 0) : ZMod d × ZMod 2), ((((n - 1) / 2 : ℕ) : ZMod d), (1 : ZMod 2)))
  | .B d k _ => ((1 : ZMod ((d : ℕ) + 1)), (((k : ℕ) + 1 : ℕ) : ZMod ((d : ℕ) + 1)))
  | .C => ((1 : ZMod (n - 1)), (0 : ZMod (n - 1)))
  | .D _ => ((1 : ℤ), (((n - 1) / 2 : ℕ) : ℤ))

theorem Index.hasDegrees (i : Index n) :
    HasDegrees (β := 0) (γ := 1) (i.grading K) i.degrees.1 i.degrees.2 := by
  rcases i with ⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn
  · exact hasDegrees_grading (compat_of K (compatAeven n d))
  · exact hasDegrees_grading (compat_of K (compatAodd hn d))
  · exact hasDegrees_grading (compat_of K (compatB h))
  · exact hasDegrees_grading (compat_of K (compatC n))
  · exact hasDegrees_grading (compat_of K (compatD hn))

theorem Index.hasCode (hn4 : 4 ≤ n) (i : Index n) :
    HasCode n i.degrees.1 i.degrees.2 i.code.1 i.code.2 := by
  rcases i with ⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn
  · exact hasCode_Aeven hn (by omega) (by omega)
  · exact hasCode_Aodd (by omega) _
  · exact hasCode_zmod (by omega) (by omega) (by omega) (by omega)
  · exact hasCode_C (by omega)
  · exact hasCode_D (by omega)

theorem Index.coded (hn : 4 ≤ n) (i : Index n) :
    Coded (β := 0) (γ := 1) (i.grading K) i.code.1 i.code.2 :=
  ⟨_, _, i.hasDegrees K, i.hasCode hn⟩

theorem Index.code_injective (hn4 : 4 ≤ n) : Function.Injective (Index.code (n := n)) := by
  rintro (⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn)
    (⟨hn', d'⟩ | ⟨hn', d'⟩ | ⟨d', k', h'⟩ | _ | hn') he <;>
    simp only [Index.code, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, and_true,
      Nat.add_right_cancel_iff, true_and] at he
  · rw [Fin.ext he]
  · exact absurd hn (Nat.not_even_iff_odd.2 hn')
  · exact absurd hn' (Nat.not_even_iff_odd.2 hn)
  · rw [Fin.ext he]
  · obtain ⟨h1, h2⟩ := he
    obtain rfl := Fin.ext h1
    obtain rfl := Fin.ext h2
    rfl
  · exact he.1.elim
  · exact he.1.elim
  · exact he.1.elim
  · rfl
  · omega
  · exact he.1.elim
  · omega
  · rfl

/-- Lemma (g:lem:F3hom), the solutions of `2 y = (n-1) x`. -/
theorem exists_code_eq (hn : 4 ≤ n) {G : Type*} [AddCommGroup G] {x y : G} {d : ℕ}
    {o : Option ℕ} (h : HasCode n x y d o) (hxy : 2 • y = (n - 1) • x) :
    ∃ i : Index n, i.code = (d, o) := by
  have hd := h.d_le
  rcases o with _ | k
  · rcases Nat.even_or_odd n with he | ho
    · exact ⟨.Aeven he ⟨d, by omega⟩, rfl⟩
    · exact ⟨.Aodd ho ⟨d, by omega⟩, rfl⟩
  obtain ⟨hk, hkn, hkd⟩ := h.bound k rfl
  have hy := (h.last k hk hkn).2 ⟨k, rfl, Nat.ModEq.refl k⟩
  rw [← hy, ← mul_nsmul', nsmul_eq_nsmul_iff_modEq] at hxy
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have hk2 : 2 * k = n - 1 ∨ k = n - 1 := by
      have he : addOrderOf x = 0 ∨ n - 1 ≤ addOrderOf x := by
        by_contra! hcon
        have := (h.chain 1 (1 + addOrderOf x) le_rfl (by omega) (by omega) (by omega)).1
          (by rw [add_nsmul, addOrderOf_nsmul_eq_zero, add_zero])
        rw [Nat.modEq_zero_iff] at this
        omega
      rcases he with he | he
      · rw [he, Nat.modEq_zero_iff] at hxy
        exact Or.inl hxy
      · generalize addOrderOf x = e at hxy he
        rcases le_total (2 * k) (n - 1) with hle | hle
        · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 hxy
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · left; omega
          · have := Nat.le_mul_of_pos_right e ht0
            omega
        · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 hxy.symm
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · left; omega
          · have := Nat.le_mul_of_pos_right e ht0
            right; omega
    rcases hk2 with hk2 | rfl
    · have ho : Odd n := ⟨k, by omega⟩
      refine ⟨.D ho, ?_⟩
      rw [Index.code, ← hk2, Nat.mul_div_cancel_left _ two_pos]
    · exact ⟨.C, rfl⟩
  · rw [order_of_hasCode h hd0] at hxy
    have := hkd (by omega)
    refine ⟨.B ⟨d - 1, by omega⟩ ⟨k - 1, by simp only; omega⟩ ?_, ?_⟩
    · simpa only [Nat.sub_add_cancel hk, Nat.sub_add_cancel hd0] using hxy
    · simp only [Index.code, Nat.sub_add_cancel hk, Nat.sub_add_cancel hd0]

variable {K}

/-! ### The homogeneous subspaces -/

/-- (g:thm:F3), `A_0`, `A_d` for even `n`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has the degree
`\overline{2r}`. -/
theorem gradingAeven_comp (hn : Even n) {d r : ℕ} (hd : d ≤ n - 2) (hr : 1 ≤ r) (hrn : r ≤ n - 1)
    (hrd : d ≠ 0 → r ≤ d) : (gradingAeven K n d).comp ((2 * r : ℕ) : ZMod (2 * d)) =
      Submodule.span K ((F3 K n).vec '' resClass (n - 1) d r) := by
  exact (hasDegrees_grading (compat_of K (compatAeven n d))).comp_class
    (hasCode_Aeven hn (by omega) hd) hr hrn hrd (by simp) (by simp [mul_comm])

/-- (g:thm:F3), `A_0`, `A_d` for even `n`: `⟨e_n⟩` has the degree `\overline{n-1}`. -/
theorem gradingAeven_comp_last (hn : Even n) (hn0 : 1 ≤ n) (d : ℕ) :
    (gradingAeven K n d).comp ((n - 1 : ℕ) : ZMod (2 * d)) =
      Submodule.span K {(F3 K n).vec n} := by
  refine (hasDegrees_grading (compat_of K (compatAeven n d))).comp_last fun k _ _ => ?_
  have := double_ne hn hn0 (ZMod.addOrderOf_one (2 * d)) k
  simpa only [nsmul_one, Nat.cast_ofNat] using this

/-- (g:thm:F3), `A_0`, `A_d` for odd `n`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has the degree
`(r̄, 0)`. -/
theorem gradingAodd_comp (hn : Odd n) {d r : ℕ} (hd : d ≤ n - 2) (hr : 1 ≤ r) (hrn : r ≤ n - 1)
    (hrd : d ≠ 0 → r ≤ d) : (gradingAodd K hn d).comp ((r : ZMod d), 0) =
      Submodule.span K ((F3 K n).vec '' resClass (n - 1) d r) := by
  exact (hasDegrees_grading (compat_of K (compatAodd hn d))).comp_class
    (hasCode_Aodd hd _) hr hrn hrd (by simp) (by simp)

/-- (g:thm:F3), `A_0`, `A_d` for odd `n`: `⟨e_n⟩` has the degree `(\overline{(n-1)/2}, 1)`. -/
theorem gradingAodd_comp_last (hn : Odd n) (d : ℕ) :
    (gradingAodd K hn d).comp ((((n - 1) / 2 : ℕ) : ZMod d), 1) =
      Submodule.span K {(F3 K n).vec n} := by
  refine (hasDegrees_grading (compat_of K (compatAodd hn d))).comp_last fun k _ _ h => ?_
  simpa using congrArg Prod.snd h

/-- (g:thm:F3), `B_{d,k}`: `⟨e_r, e_{r+d}, …, e_{r+m_r d}⟩` has the degree `r̄`, `r ≠ k`. -/
theorem gradingB_comp {d k r : ℕ} (h : 2 * k ≡ n - 1 [MOD d]) (hd : d ≤ n - 2) (hk : 1 ≤ k)
    (hkd : k ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d) (hrk : r ≠ k) :
    (gradingB K h).comp (r : ZMod d) =
      Submodule.span K ((F3 K n).vec '' resClass (n - 1) d r) := by
  exact (hasDegrees_grading (compat_of K (compatB h))).comp_class
    (hasCode_zmod hd hk (by omega) fun _ => hkd) hr (by omega) (fun _ => hrd) (by simpa using hrk)
    (nsmul_one r).symm

/-- (g:thm:F3), `B_{d,k}`: `⟨e_k, e_{k+d}, …, e_{k+m_k d}, e_n⟩` has the degree `k̄`. -/
theorem gradingB_comp_self {d k : ℕ} (h : 2 * k ≡ n - 1 [MOD d]) (hd : d ≤ n - 2) (hk : 1 ≤ k)
    (hkd : k ≤ d) : (gradingB K h).comp (k : ZMod d) =
      Submodule.span K ((F3 K n).vec '' insert n (resClass (n - 1) d k)) := by
  exact (hasDegrees_grading (compat_of K (compatB h))).comp_class_self
    (hasCode_zmod hd hk (by omega) fun _ => hkd) (nsmul_one k).symm

/-- (g:thm:F3): `B_{1,1}` is the trivial grading. -/
theorem gradingB_one : (gradingB K (n := n) (d := 1) (k := 1) (Nat.modEq_one)).comp 0 = ⊤ := by
  exact (hasDegrees_grading _).comp_eq_top _

/-- (g:thm:F3), the numbers `k ∈ {1, …, d}` with `2k ≡ n - 1 (mod d)`: exactly one for odd `d`; for
even `d` there are two, `k ≡ (n-1)/2` and `k ≡ (n-1)/2 + d/2 (mod d)`, if `n` is odd, and none if
`n` is even. -/
theorem solutions (hn : 4 ≤ n) {d : ℕ} (hd : 1 ≤ d) :
    (Odd d → ∃! k, 1 ≤ k ∧ k ≤ d ∧ 2 * k ≡ n - 1 [MOD d]) ∧
    (Even d → Odd n →
      (∀ k, 2 * k ≡ n - 1 [MOD d] ↔ k ≡ (n - 1) / 2 [MOD d] ∨ k ≡ (n - 1) / 2 + d / 2 [MOD d]) ∧
      ¬ (n - 1) / 2 ≡ (n - 1) / 2 + d / 2 [MOD d]) ∧
    (Even d → Even n → ¬ ∃ k, 2 * k ≡ n - 1 [MOD d]) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · obtain ⟨hs, ⟨⟨k, hk⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 (card_odd h (n - 1))
    refine ⟨(k : ℕ) + 1, ⟨by omega, by omega, hk⟩, fun l ⟨hl, hld, hl2⟩ => ?_⟩
    have := hs.elim ⟨⟨l - 1, by omega⟩, by simpa only [Nat.sub_add_cancel hl] using hl2⟩ ⟨k, hk⟩
    have := congrArg (fun z => ((z.val : Fin d) : ℕ)) this
    simp only at this
    omega
  · obtain ⟨c, rfl⟩ := even_iff_exists_two_mul.1 h
    obtain ⟨q, rfl⟩ := h'
    simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ two_pos]
    refine ⟨fun k => two_mul_modEq_iff, fun hq => ?_⟩
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 hq)
    omega
  · rintro ⟨k, hk⟩
    exact not_modEq_of_even h (Nat.Even.sub_odd (by omega) h' odd_one) hk

/-- (g:thm:F3), `C`: `⟨e_j⟩` has the degree `j̄`, `1 ≤ j ≤ n - 2`. -/
theorem gradingC_comp {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 2) :
    (gradingC K n).comp (j : ZMod (n - 1)) = Submodule.span K {(F3 K n).vec j} := by
  refine ((hasDegrees_grading (compat_of K (compatC n))).comp_class (hasCode_C (by omega)) hj
    (by omega) (by simp) ?_ (nsmul_one j).symm).trans ?_
  · rintro k hk rfl
    rw [Option.mem_def, Option.some.injEq] at hk
    omega
  · rw [resClass_zero hj (by omega), Set.image_singleton]
    rfl

/-- (g:thm:F3), `C`: `⟨e_{n-1}, e_n⟩` has the degree `0`. -/
theorem gradingC_comp_zero (hn : 4 ≤ n) :
    (gradingC K n).comp 0 = Submodule.span K {(F3 K n).vec (n - 1), (F3 K n).vec n} := by
  refine ((hasDegrees_grading (compat_of K (compatC n))).comp_class_self (hasCode_C (by omega))
    ?_).trans ?_
  · rw [nsmul_one, ZMod.natCast_self]
  · rw [resClass_zero (by omega) le_rfl, Set.image_pair, Set.pair_comm]
    rfl

/-- (g:thm:F3), `D`: `⟨e_j⟩` has the degree `j`, `j ≠ (n-1)/2`. -/
theorem gradingD_comp (hn : Odd n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (hj2 : j ≠ (n - 1) / 2) :
    (gradingD K hn).comp (j : ℤ) = Submodule.span K {(F3 K n).vec j} := by
  refine ((hasDegrees_grading (compat_of K (compatD hn))).comp_class (hasCode_D ?_) hj
    hjn (by simp) (by simpa using hj2) (nsmul_one j).symm).trans ?_
  · obtain ⟨q, rfl⟩ := hn
    omega
  · rw [resClass_zero hj hjn, Set.image_singleton]
    rfl

/-- (g:thm:F3), `D`: `⟨e_{(n-1)/2}, e_n⟩` has the degree `(n-1)/2`. -/
theorem gradingD_comp_self (hn : Odd n) (hn4 : 4 ≤ n) :
    (gradingD K hn).comp (((n - 1) / 2 : ℕ) : ℤ) =
      Submodule.span K {(F3 K n).vec ((n - 1) / 2), (F3 K n).vec n} := by
  refine ((hasDegrees_grading (compat_of K (compatD hn))).comp_class_self (hasCode_D (by omega))
    (nsmul_one ((n - 1) / 2)).symm).trans ?_
  rw [resClass_zero (by omega) (by omega), Set.image_pair, Set.pair_comm]
  rfl

/-! ### Classification -/

/-- Lemma (g:lem:F3hom): if `e_1` and `e_n` are homogeneous, the grading is equivalent to one of the
gradings of (g:thm:F3). -/
theorem equivalent_of_homogeneous [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F3 K n).parity G) {x y : G} (hx : (F3 K n).vec 1 ∈ Γ.comp x)
    (hy : (F3 K n).vec n ∈ Γ.comp y) : ∃ i : Index n, Γ.Equivalent (i.grading K) := by
  obtain ⟨d, o, hc⟩ := exists_code n x y
  obtain ⟨i, hi⟩ := exists_code_eq hn hc ((compat_of_homogeneous hn Γ hx hy).2 one_ne_zero)
  refine ⟨i, (Coded.equivalent_iff hn isF3 ⟨x, y, hasDegrees_of_homogeneous hn hx hy, hc⟩
    (i.coded K hn)).2 ?_⟩
  rw [hi]
  exact ⟨rfl, rfl⟩

/-- Theorem (g:thm:F3): every grading of `F_3^n` by an abelian group is equivalent to exactly one of
the gradings `A_0`, `A_d`, `B_{d,k}`, `C` and (for odd `n`) `D`. -/
theorem gradings_classification [CharZero K] (hn : 4 ≤ n) {G : Type*} [AddCommGroup G]
    (Γ : Grading (F3 K n).parity G) : ∃! i : Index n, Γ.Equivalent (i.grading K) := by
  obtain ⟨Γ', x, y, hΓ, hx, hy⟩ := exists_homogeneous hn isF3 Γ
  obtain ⟨i, hi⟩ := equivalent_of_homogeneous hn Γ' hx hy
  refine ⟨i, hΓ.trans hi, fun j hj => Index.code_injective hn (Prod.ext_iff.2 ?_)⟩
  exact (Coded.equivalent_iff hn isF3 (j.coded K hn) (i.coded K hn)).1
    (hj.symm.trans (hΓ.trans hi))

/-- Corollary (g:cor:F3count): `F_3^{2m}` has exactly `3m - 1` gradings up to equivalence. -/
theorem card_index_even {m : ℕ} (hm : 2 ≤ m) : Nat.card (Index (2 * m)) = 3 * m - 1 := by
  have he : ¬ Odd (2 * m) := Nat.not_odd_iff_even.2 (even_two_mul m)
  let e : Index (2 * m) ≃ Fin (2 * m - 1) ⊕ ((d : Fin (2 * m - 2)) ×
      {k : Fin ((d : ℕ) + 1) // 2 * ((k : ℕ) + 1) ≡ 2 * m - 1 [MOD (d : ℕ) + 1]}) ⊕ Unit :=
    { toFun := fun
        | .Aeven _ d => .inl d
        | .Aodd h _ => absurd h he
        | .B d k h => .inr (.inl ⟨d, k, h⟩)
        | .C => .inr (.inr ())
        | .D h => absurd h he
      invFun := fun
        | .inl d => .Aeven (even_two_mul m) d
        | .inr (.inl ⟨d, k, h⟩) => .B d k h
        | .inr (.inr _) => .C
      left_inv := by
        rintro (_ | ⟨h, _⟩ | _ | _ | h)
        · rfl
        · exact absurd h he
        · rfl
        · rfl
        · exact absurd h he
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_fin, Nat.card_unique,
    Fin.sum_univ_eq_sum_range (fun d => Nat.card
      {k : Fin (d + 1) // 2 * ((k : ℕ) + 1) ≡ 2 * m - 1 [MOD d + 1]}) (2 * m - 2),
    show 2 * m - 2 = 2 * (m - 1) by omega, sum_card_odd ⟨m - 1, by omega⟩]
  omega

/-- Corollary (g:cor:F3count): `F_3^{2m+1}` has exactly `5m` gradings up to equivalence. -/
theorem card_index_odd {m : ℕ} (hm : 2 ≤ m) : Nat.card (Index (2 * m + 1)) = 5 * m := by
  have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
  have he : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.2 ho
  let e : Index (2 * m + 1) ≃ Fin (2 * m) ⊕ ((d : Fin (2 * m + 1 - 2)) ×
      {k : Fin ((d : ℕ) + 1) // 2 * ((k : ℕ) + 1) ≡ 2 * m [MOD (d : ℕ) + 1]}) ⊕ Unit ⊕ Unit :=
    { toFun := fun
        | .Aeven h _ => absurd h he
        | .Aodd _ d => .inl d
        | .B d k h => .inr (.inl ⟨d, k, h⟩)
        | .C => .inr (.inr (.inl ()))
        | .D _ => .inr (.inr (.inr ()))
      invFun := fun
        | .inl d => .Aodd ho d
        | .inr (.inl ⟨d, k, h⟩) => .B d k h
        | .inr (.inr (.inl _)) => .C
        | .inr (.inr (.inr _)) => .D ho
      left_inv := by
        rintro (⟨h, _⟩ | _ | _ | _ | _)
        · exact absurd h he
        all_goals rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_fin,
    Nat.card_unique, Fin.sum_univ_eq_sum_range (fun d => Nat.card
      {k : Fin (d + 1) // 2 * ((k : ℕ) + 1) ≡ 2 * m [MOD d + 1]}) (2 * m + 1 - 2),
    show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega, sum_card_even (even_two_mul m)]
  omega

/-! ### Toral and cyclic gradings (g:prop:cyclicF3) -/

/-- The units `a`, `b` with `b² = a^{n-1}` for which `t_{a,b}` gives the partition of a member of
the list (proof of g:prop:cyclicF3). -/
theorem exists_t_of_index [CharZero K] [IsAlgClosed K] (hn4 : 4 ≤ n) (i : Index n)
    (hi : ¬ ∃ hn d, i = .Aodd hn d ∧ Even (d : ℕ) ∧ 2 ≤ (d : ℕ)) :
    ∃ a b : Kˣ, b ^ 2 = a ^ (n - 1) ∧
      HasCode n (Additive.ofMul a) (Additive.ofMul b) i.code.1 i.code.2 := by
  rcases i with ⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn <;> simp only [Index.code]
  · obtain ⟨c, hc⟩ := exists_addOrderOf K (2 * d)
    exact ⟨c ^ 2, c ^ (n - 1), by rw [← pow_mul, ← pow_mul, mul_comm],
      hasCode_double hn (by omega) (by omega) hc rfl rfl⟩
  · have h2 : (((n - 1) / 2) * 2) = n - 1 := by
      obtain ⟨q, rfl⟩ := hn
      omega
    have hdodd : (d : ℕ) = 0 ∨ Odd (d : ℕ) := by
      by_contra! hcon
      obtain ⟨q, hq⟩ := hcon.2
      exact hi ⟨hn, d, rfl, hcon.2, by omega⟩
    have key : ∃ a : Kˣ, addOrderOf (Additive.ofMul a) = d ∧
        ∀ i, a ^ i ≠ -a ^ ((n - 1) / 2) := by
      rcases hdodd with hd | hd
      · refine ⟨Units.mk0 2 two_ne_zero, ?_, fun i hi => ?_⟩
        · rw [hd, addOrderOf_eq_zero_iff']
          intro l hl h
          have h3 : (2 : K) ^ l = 2 ^ 0 := by
            have := congrArg (fun u : Additive Kˣ => (u.toMul : K)) h
            simpa using this
          have := two_pow_inj h3
          omega
        · have h3 : (2 : K) ^ i + 2 ^ ((n - 1) / 2) = 0 := by
            have := congrArg (fun u : Kˣ => (u : K)) hi
            simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_mk0] at this
            rw [this, neg_add_cancel]
          have h4 : ((2 ^ i + 2 ^ ((n - 1) / 2) : ℕ) : K) = 0 := by
            push_cast
            exact h3
          exact absurd (Nat.cast_eq_zero.1 h4) (by positivity)
      · obtain ⟨a, ha⟩ := exists_addOrderOf K (d : ℕ)
        refine ⟨a, ha, fun i hi => ?_⟩
        have had : a ^ (d : ℕ) = 1 := by
          rw [addOrderOf_ofMul_eq_orderOf] at ha
          rw [← ha, pow_orderOf_eq_one]
        have h3 := congrArg (fun u : Kˣ => (u : K)) (congrArg (· ^ (d : ℕ)) hi)
        simp only [← pow_mul, hd.neg_pow] at h3
        rw [mul_comm i, mul_comm (_ / 2), pow_mul, pow_mul, had, one_pow, one_pow] at h3
        norm_num at h3
    obtain ⟨a, ha, hne⟩ := key
    refine ⟨a, -a ^ ((n - 1) / 2), by rw [neg_sq, ← pow_mul, h2], ?_⟩
    exact hasCode_none (by omega) ha fun i _ _ h => hne i h
  · obtain ⟨a, ha⟩ := exists_addOrderOf K ((d : ℕ) + 1)
    refine ⟨a, a ^ ((k : ℕ) + 1), ?_, ?_⟩
    · rw [← pow_mul, mul_comm]
      exact (chain_of_order ha _ _).2 h
    · exact hasCode_some (by omega) ha (by omega) (by omega) (by omega) rfl
  · obtain ⟨a, ha⟩ := exists_addOrderOf K (n - 1)
    refine ⟨a, 1, ?_, hasCode_order_pred (by omega) ha rfl⟩
    rw [addOrderOf_ofMul_eq_orderOf] at ha
    rw [one_pow, ← ha, pow_orderOf_eq_one]
  · obtain ⟨a, ha⟩ := exists_addOrderOf K 0
    refine ⟨a, a ^ ((n - 1) / 2), ?_, ?_⟩
    · rw [← pow_mul]
      congr 1
      obtain ⟨q, rfl⟩ := hn
      omega
    · exact hasCode_some (by omega) ha (by omega) (by omega) (by simp) rfl

/-- Every grading of `F_3^{2m}` is the eigenspace decomposition of a conjugate of some
`t_{a,b}`. -/
theorem exists_eigen_even [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m) {G : Type*}
    [AddCommGroup G] (Γ : Grading (F3 K (2 * m)).parity G) :
    ∃ i : Index (2 * m), Γ.Equivalent (i.grading K) ∧
      ∃ φ ∈ F3.torusEven K m, (i.grading K).IsEigenDecomposition {φ} := by
  obtain ⟨i, hi, -⟩ := gradings_classification (by omega) Γ
  obtain ⟨a, b, hb, hab⟩ := exists_t_of_index (K := K) (by omega) i fun ⟨hn, _⟩ =>
    Nat.not_odd_iff_even.2 (even_two_mul m) hn
  obtain ⟨φ, hφ⟩ := F3.exists_t (K := K) (n := 2 * m) (by omega) a.ne_zero (b := b)
    (by rw [← Units.val_pow_eq_pow_val, hb, Units.val_pow_eq_pow_val])
  refine ⟨i, hi, φ, ?_, (i.coded K (by omega)).isEigenDecomposition hφ hab⟩
  rw [← F3.D_eq_even hm]
  exact hφ.mem_D

/-- Proposition (g:prop:cyclicF3), (A): all gradings of `F_3^{2m}` are toral. -/
theorem isToral_even [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m) {G : Type*}
    [AddCommGroup G] (Γ : Grading (F3 K (2 * m)).parity G) : Γ.IsToral := by
  obtain ⟨i, hΓ, φ, hφ, h⟩ := exists_eigen_even hm Γ
  exact .of_equivalent hΓ ⟨_, F3.isTorus_even hm, {φ}, by simpa using hφ, h⟩

/-- Proposition (g:prop:cyclicF3), (A): all gradings of `F_3^{2m}` are cyclic. -/
theorem isCyclic_even [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m) {G : Type*}
    [AddCommGroup G] (Γ : Grading (F3 K (2 * m)).parity G) : Γ.IsCyclic := by
  obtain ⟨i, hΓ, φ, hφ, h⟩ := exists_eigen_even hm Γ
  exact .of_equivalent hΓ (isCyclic_of_isEigenDecomposition h)

/-- The toral gradings in the list for `F_3^{2m+1}` (g:prop:cyclicF3): `D`, and `B_{d,k}` with
`k ≡ m (mod d)`. -/
def Index.ToralType {m : ℕ} : Index (2 * m + 1) → Prop
  | .Aeven _ _ => False
  | .Aodd _ _ => False
  | .B d k _ => (k : ℕ) + 1 ≡ m [MOD (d : ℕ) + 1]
  | .C => False
  | .D _ => True

/-- A grading of `F_3^{2m+1}` with `deg e_1 = x`, `deg e_n = y` is toral iff `y = m x` (proof of
g:prop:cyclicF3). -/
theorem isToral_iff_degrees [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m) {G : Type*}
    [AddCommGroup G] {Γ : Grading (F3 K (2 * m + 1)).parity G} {x y : G}
    (h : HasDegrees (β := 0) (γ := 1) Γ x y) : Γ.IsToral ↔ y = m • x := by
  constructor
  · intro ht
    obtain ⟨r, Δ, hΔ⟩ := ht.exists_free_refinement isSuperalgebra
    obtain ⟨φ, hφ, u, v, hk, hn, -, -, hk', hn'⟩ := exists_normal_form (by omega) isF3 Δ
    have h1 := hk' 1 le_rfl (by omega)
    rw [one_nsmul] at h1
    have huv := (compat_of_homogeneous (by omega) _ h1 hn').2 one_ne_zero
    have hv : v = m • u := by
      funext j
      have := congrFun huv j
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
        at this ⊢
      linarith
    have hm' := hk m (by omega) (by omega)
    rw [← hv] at hm'
    obtain ⟨g, hg⟩ := hΔ v
    have e1 := h.deg_eq (hg hn) (by omega) le_rfl (aut_coord_last_ne_zero (by omega) isF3 φ)
    have e2 := h.deg_eq (hg hm') (by omega : 1 ≤ m) (by omega) (by
      rw [(aut_triangular (by omega) isF3 φ).2 m (by omega) (by omega)]
      exact pow_ne_zero _ (aut_coord_one_ne_zero (by omega) isF3 φ))
    rw [deg_last] at e1
    rw [deg_of_lt x y (by omega)] at e2
    rw [e1, e2]
  · rintro rfl
    obtain ⟨d, o, hc⟩ := exists_code (2 * m + 1) x (m • x)
    obtain ⟨a, ha⟩ := exists_addOrderOf K d
    obtain ⟨φ, hφ⟩ := F3.exists_t (K := K) (n := 2 * m + 1) (by omega) a.ne_zero (b := a ^ m)
      (by rw [← pow_mul, mul_comm, Nat.add_sub_cancel])
    rw [← Units.val_pow_eq_pow_val] at hφ
    refine ⟨_, F3.isTorus_odd hm, {φ}, ?_, Coded.isEigenDecomposition ⟨x, _, h, hc⟩ hφ
      (hasCode_transfer (by omega) (by omega) hc ha)⟩
    rw [Set.singleton_subset_iff]
    exact ⟨(a, a ^ m), ⟨a, rfl⟩, hφ⟩

/-- Proposition (g:prop:cyclicF3), (B): a grading of `F_3^{2m+1}` with homogeneous `e_1`, `e_n` is
toral iff `e_{2m+1}` and `e_m` lie in the same homogeneous subspace. -/
theorem isToral_iff_sameComponent [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m) {G : Type*}
    [AddCommGroup G] (Γ : Grading (F3 K (2 * m + 1)).parity G) {x y : G}
    (hx : (F3 K (2 * m + 1)).vec 1 ∈ Γ.comp x)
    (hy : (F3 K (2 * m + 1)).vec (2 * m + 1) ∈ Γ.comp y) :
    Γ.IsToral ↔
      Γ.SameComponent ((F3 K (2 * m + 1)).vec (2 * m + 1)) ((F3 K (2 * m + 1)).vec m) := by
  have hd := hasDegrees_of_homogeneous (by omega) hx hy
  rw [isToral_iff_degrees hm hd]
  refine Iff.trans ?_ (hd.sameComponent_iff (by omega) le_rfl (by omega) (by omega)).symm
  rw [deg_last, deg_of_lt x y (by omega)]

/-- Proposition (g:prop:cyclicF3), (B): the toral gradings of `F_3^{2m+1}` are, up to equivalence,
`D` and `B_{d,k}` with `k ≡ m (mod d)`. -/
theorem index_isToral_iff [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    (i : Index (2 * m + 1)) : (i.grading K).IsToral ↔ i.ToralType := by
  rw [isToral_iff_degrees hm (i.hasDegrees K)]
  rcases i with ⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn
  · exact absurd hn (Nat.not_even_iff_odd.2 (odd_two_mul_add_one m))
  · refine iff_of_false (fun h => ?_) id
    have := congrArg Prod.snd h
    change (1 : ZMod 2) = (m • ((1 : ZMod (d : ℕ)), (0 : ZMod 2))).2 at this
    simp at this
  · change (((k : ℕ) + 1 : ℕ) : ZMod ((d : ℕ) + 1)) = m • (1 : ZMod ((d : ℕ) + 1)) ↔ _
    rw [nsmul_one, ZMod.natCast_eq_natCast_iff]
    exact Iff.rfl
  · refine iff_of_false (fun h => ?_) id
    change (0 : ZMod (2 * m + 1 - 1)) = m • (1 : ZMod (2 * m + 1 - 1)) at h
    rw [nsmul_one, eq_comm, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine iff_of_true ?_ trivial
    change (((2 * m + 1 - 1) / 2 : ℕ) : ℤ) = m • (1 : ℤ)
    rw [nsmul_one, show (2 * m + 1 - 1) / 2 = m by omega]

/-- Proposition (g:prop:cyclicF3), (B): there are `2m` classes of toral gradings. -/
theorem card_toral {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {i : Index (2 * m + 1) // i.ToralType} = 2 * m := by
  have hrep : ∀ d : Fin (2 * m + 1 - 2), ∃ k : Fin ((d : ℕ) + 1),
      (k : ℕ) + 1 ≡ m [MOD (d : ℕ) + 1] := fun d => by
    obtain ⟨k, hk, hkd, h⟩ := exists_rep (Nat.succ_pos (d : ℕ)) m
    exact ⟨⟨k - 1, by omega⟩, by simpa only [Nat.sub_add_cancel hk] using h⟩
  choose k hk using hrep
  let f : Option (Fin (2 * m + 1 - 2)) → {i : Index (2 * m + 1) // i.ToralType}
    | none => ⟨.D (odd_two_mul_add_one m), trivial⟩
    | some d => ⟨.B d (k d) ((hk d).mul_left 2), hk d⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | d) (_ | d') h
      · rfl
      · exact absurd (congrArg Subtype.val h) (by simp [f])
      · exact absurd (congrArg Subtype.val h) (by simp [f])
      · have := congrArg Subtype.val h
        simp only [f, Index.B.injEq] at this
        rw [this.1]
    · rintro ⟨_ | _ | ⟨d, l, h⟩ | _ | _, hi⟩
      · exact hi.elim
      · exact hi.elim
      · refine ⟨some d, ?_⟩
        have hl : k d = l := Fin.ext (Nat.succ_injective (rep_unique (Nat.succ_pos _) (k d).isLt
          (Nat.succ_pos _) l.isLt ((hk d).trans (Nat.ModEq.symm hi))))
        subst hl
        rfl
      · exact hi.elim
      · exact ⟨none, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]
  omega

/-- Proposition (g:prop:cyclicF3), (B): there are `3m` classes of non-toral gradings. -/
theorem card_not_toral {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {i : Index (2 * m + 1) // ¬ i.ToralType} = 3 * m := by
  classical
  have h := card_index_odd hm
  have : Finite (Index (2 * m + 1)) := Nat.finite_of_card_ne_zero (by omega)
  rw [← Nat.card_congr (Equiv.sumCompl (Index.ToralType (m := m))), Nat.card_sum,
    card_toral hm] at h
  omega

/-- Proposition (g:prop:cyclicF3), (B): `B_{d,k}` is not in the toral list iff `d` is even and
`k ≡ m + d/2 (mod d)`. -/
theorem not_toralType_B_iff {m : ℕ} (d : Fin (2 * m + 1 - 2)) (k : Fin ((d : ℕ) + 1))
    (h : 2 * ((k : ℕ) + 1) ≡ 2 * m + 1 - 1 [MOD (d : ℕ) + 1]) :
    ¬ (Index.B d k h).ToralType ↔
      Even ((d : ℕ) + 1) ∧ (k : ℕ) + 1 ≡ m + ((d : ℕ) + 1) / 2 [MOD (d : ℕ) + 1] := by
  have key : ∀ D l : ℕ, 1 ≤ D → 2 * l ≡ 2 * m [MOD D] →
      (¬ l ≡ m [MOD D] ↔ Even D ∧ l ≡ m + D / 2 [MOD D]) := by
    intro D l hD hl
    rcases Nat.even_or_odd D with he | ho
    · obtain ⟨c, rfl⟩ := even_iff_exists_two_mul.1 he
      rw [Nat.mul_div_cancel_left _ two_pos]
      constructor
      · exact fun hne => ⟨even_two_mul c, (two_mul_modEq_iff.1 hl).resolve_left hne⟩
      · rintro ⟨-, h1⟩ h2
        have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 (h2.symm.trans h1))
        omega
    · refine iff_of_false (not_not.2 ?_) fun h => Nat.not_even_iff_odd.2 ho h.1
      exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.2 ho) hl
  exact key _ _ (Nat.succ_pos _) h

/-- The partition of `A_d` with even `d ≥ 2` is not given by one automorphism (proof of
g:prop:cyclicF3). -/
theorem not_isCyclic_of_even [CharZero K] (hn4 : 4 ≤ n) (hn : Odd n) {G : Type*} [AddCommGroup G]
    {Γ : Grading (F3 K n).parity G} {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    (h : Coded (β := 0) (γ := 1) Γ d none) : ¬ Γ.IsCyclic := by
  rintro ⟨φ, -, hφ⟩
  obtain ⟨x, y, hxy, hc⟩ := h
  have hdn := hc.d_le
  have hvec : ∀ k, 1 ≤ k → k ≤ n → ∃ c : K, φ ((Fil K n 0 1).vec k) = c • (Fil K n 0 1).vec k := by
    intro k hk hkn
    have hmem := hxy k hk hkn
    obtain ⟨χ, hχ⟩ := hφ _ fun h0 => vec_ne_zero hk hkn ((Submodule.mem_bot K).1 (h0 ▸ hmem))
    exact ⟨χ φ, (hχ _).1 hmem φ rfl⟩
  obtain ⟨a, ha⟩ := hvec 1 le_rfl (by omega)
  obtain ⟨b, hb⟩ := hvec n (by omega) le_rfl
  obtain ⟨ha0, hb0, hr, hdiag⟩ := isDiag_of_apply hn4 isF3 ha hb
  lift a to Kˣ using ha0.isUnit
  lift b to Kˣ using hb0.isUnit
  have hcode := (hxy.isEigenDecomposition_iff hdiag).1 hφ
  have hc' : HasCode n (Additive.ofMul a) (Additive.ofMul b) d none := by
    refine .of_none hdn (fun i j hi hin hj hjn => ?_) fun i hi hin h => ?_
    · rw [← hc.chain i j hi hin hj hjn]
      have := hcode i j hi (by omega) hj (by omega)
      rw [deg_of_lt _ _ (by omega), deg_of_lt _ _ (by omega), deg_of_lt _ _ (by omega),
        deg_of_lt _ _ (by omega)] at this
      exact this.symm
    · have := hcode i n hi (by omega) (by omega) le_rfl
      rw [deg_of_lt _ _ (by omega), deg_last, deg_of_lt _ _ (by omega), deg_last] at this
      have := (hc.last i hi hin).1 (this.2 h)
      simp at this
  have ho := order_of_hasCode hc' (by omega)
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨c, rfl⟩ := even_iff_exists_two_mul.1 hd
  have hbs : (b : K) ^ 2 = ((a : K) ^ m) ^ 2 := by
    rw [F3.rel_iff.1 hr, ← pow_mul, mul_comm m 2, Nat.add_sub_cancel]
  have hac : (a : K) ^ c = -1 := by
    have h1 : ((a : K) ^ c) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val]
      rw [addOrderOf_ofMul_eq_orderOf] at ho
      rw [← ho, pow_orderOf_eq_one, Units.val_one]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm)).resolve_left fun h2 => ?_
    have h3 : c • Additive.ofMul a = 0 := Additive.toMul.injective (Units.ext (by simpa using h2))
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h3)
    omega
  have hex : ∃ l, (b : K) = (a : K) ^ l := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbs with h1 | h1
    · exact ⟨m, h1⟩
    · exact ⟨m + c, by rw [h1, pow_add, hac, mul_neg_one]⟩
  obtain ⟨l, hl⟩ := hex
  obtain ⟨k, hk, hkd, hkl⟩ := exists_rep (by omega : 1 ≤ 2 * c) l
  have h1 : k • Additive.ofMul a = Additive.ofMul b := by
    rw [(chain_of_order ho k l).2 hkl]
    exact Additive.toMul.injective (Units.ext (by simpa using hl.symm))
  have := (hc'.last k hk (by omega)).1 h1
  simp at this

/-- Proposition (g:prop:cyclicF3), (B): the non-cyclic gradings of `F_3^{2m+1}` are, up to
equivalence, exactly `A_d` with even `d ≥ 2`. -/
theorem index_not_isCyclic_iff [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    (i : Index (2 * m + 1)) :
    ¬ (i.grading K).IsCyclic ↔ ∃ hn d, i = .Aodd hn d ∧ Even (d : ℕ) ∧ 2 ≤ (d : ℕ) := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨a, b, hb, hab⟩ := exists_t_of_index (K := K) (by omega) i hcon
    obtain ⟨φ, hφ⟩ := F3.exists_t (K := K) (n := 2 * m + 1) (by omega) a.ne_zero (b := b)
      (by rw [← Units.val_pow_eq_pow_val, hb, Units.val_pow_eq_pow_val])
    exact h (isCyclic_of_isEigenDecomposition ((i.coded K (by omega)).isEigenDecomposition hφ hab))
  · rintro ⟨hn, d, rfl, hd, hd2⟩
    exact not_isCyclic_of_even (by omega) hn hd hd2 (Index.coded K (by omega) (.Aodd hn d))

end F3

end ZinbielGradings
