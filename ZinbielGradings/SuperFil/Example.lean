import ZinbielGradings.SuperFil.Toral

/-!
# The gradings of `D^6_{0,1}` (the example after (gs:thm:toral))

The superalgebra `D^6_{0,1}` is `(FilName.D 0 1).table 6`; it belongs to the case (E).
-/

open Module

namespace ZinbielGradings

namespace SFil

open BasisPartition

variable {K : Type*} [Field K]

theorem D6_mem_list : (.D 0 1 : FilName K) ∈ FilName.list K 6 :=
  FilName.D_mem_list.2 ⟨by decide, by simp⟩

theorem D6_mem_case : (.D 0 1 : FilName K) ∈ Case.E.members K 6 := rfl

/-- The example after (gs:thm:toral): in `D^6_{0,1}` the vectors `e_1, e_3, e_5, e_6` are odd and
`e_2, e_4` are even. -/
theorem D6_parity :
    (∀ k ∈ ({1, 3, 5, 6} : Set ℕ), (famD K 6 0 1).vec k ∈ (famD K 6 0 1).parity 1) ∧
      ∀ k ∈ ({2, 4} : Set ℕ), (famD K 6 0 1).vec k ∈ (famD K 6 0 1).parity 0 := by
  have h : ∀ k : ℕ, 1 ≤ k → k < 6 → (famD K 6 0 1).vec k ∈ (famD K 6 0 1).parity (k : ZMod 2) :=
    fun k hk hkn => ext_vec_mem_parity _ _ _ _ _ _ _ hk hkn
  constructor
  · rintro k (rfl | rfl | rfl | rfl)
    · exact h 1 (by omega) (by omega)
    · exact h 3 (by omega) (by omega)
    · exact h 5 (by omega) (by omega)
    · exact ext_last_mem_parity _ _ _ _ _ _ _ (by omega)
  · rintro k (rfl | rfl)
    · exact h 2 (by omega) (by omega)
    · exact h 4 (by omega) (by omega)

/-- The example after (gs:thm:toral): the products of `e_1, …, e_5` are those of `NF^s_5`,
`e_6 e_6 = e_4`, and the other products with `e_6` are zero. -/
theorem D6_products :
    (∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 5 → (famD K 6 0 1).vec i * (famD K 6 0 1).vec j =
        (cNFs i j : K) • (famD K 6 0 1).vec (i + j)) ∧
      (∀ i j, i ≤ 5 → j ≤ 5 → 6 ≤ i + j → (famD K 6 0 1).vec i * (famD K 6 0 1).vec j = 0) ∧
      (famD K 6 0 1).vec 6 * (famD K 6 0 1).vec 6 = (famD K 6 0 1).vec 4 ∧
      ∀ k, 1 ≤ k → k ≤ 5 → (famD K 6 0 1).vec k * (famD K 6 0 1).vec 6 = 0 ∧
        (famD K 6 0 1).vec 6 * (famD K 6 0 1).vec k = 0 := by
  refine ⟨fun i j hi hj h => ext_mul _ _ _ _ _ _ _ hi hj (by omega),
    fun i j hi hj h => ext_mul_eq_zero _ _ _ _ _ _ _ (by omega) (by omega) h,
    (ext_last_mul_last _ _ _ _ _ _ _ (by omega)).trans (one_smul _ _),
    fun k hk hkn => ⟨ext_mul_last _ _ _ _ _ _ _ (by omega), ?_⟩⟩
  obtain rfl | rfl | h : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · exact (ext_last_mul_one _ _ _ _ _ _ _ (by omega)).trans (zero_smul _ _)
  · exact (ext_last_mul_two _ _ _ _ _ _ _ (by omega)).trans (zero_smul _ _)
  · exact ext_last_mul _ _ _ _ _ _ _ h (by omega)

/-- The example after (gs:thm:toral): the `13` partitions of the gradings of `D^6_{0,1}`. -/
theorem D6_codes : Case.E.codes 6 =
    {(0, none), (1, none), (2, none), (3, none), (4, none),
      (1, some 1), (2, some 1), (2, some 2), (3, some 2), (4, some 2), (4, some 4),
      (0, some 2), (0, some 5)} := by
  ext ⟨d, o⟩
  constructor
  · rintro ((⟨d', hd, h⟩ | ⟨d', k, hd, hdn, hk, hkd, h2, h⟩) | h | h) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · have hd : d ≤ 4 := hd
      interval_cases d <;> simp
    · have hdn : d ≤ 4 := hdn
      have h2 : 2 * k ≡ 4 [MOD d] := h2
      interval_cases d <;> interval_cases k <;> first | (exfalso; revert h2; decide) | simp
    · simp
    · simp
  · have hs : ∀ d, d ≤ 4 → (d, none) ∈ Case.E.codes 6 := fun d hd => Or.inl (Or.inl ⟨d, hd, rfl⟩)
    have hp : ∀ d k, 1 ≤ d → d ≤ 4 → 1 ≤ k → k ≤ d → 2 * k ≡ 4 [MOD d] →
        (d, some k) ∈ Case.E.codes 6 := fun d k h1 h2 h3 h4 h5 =>
      Or.inl (Or.inr ⟨d, k, h1, h2, h3, h4, h5, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact hs 0 (by omega)
    · exact hs 1 (by omega)
    · exact hs 2 (by omega)
    · exact hs 3 (by omega)
    · exact hs 4 (by omega)
    · exact hp 1 1 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact hp 2 1 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact hp 2 2 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact hp 3 2 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact hp 4 2 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact hp 4 4 (by omega) (by omega) (by omega) (by omega) (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem D6_card : (Case.E.codes 6).ncard = 13 :=
  Case.ncard_codes_E (by omega) (by decide)

/-- The example after (gs:thm:toral): every grading of `D^6_{0,1}` is equivalent to exactly one of
the `13` gradings of the list. -/
theorem D6_classification [CharZero K] {G : Type*} [AddCommGroup G]
    (Γ : Grading (famD K 6 0 1).parity G) :
    ∃! z : ℕ × Option ℕ, z ∈ ({(0, none), (1, none), (2, none), (3, none), (4, none),
      (1, some 1), (2, some 1), (2, some 2), (3, some 2), (4, some 2), (4, some 4),
      (0, some 2), (0, some 5)} : Set (ℕ × Option ℕ)) ∧ ∃ Γ' : Grading (famD K 6 0 1).parity G,
      Γ'.IsDiagonal (famD K 6 0 1).e ∧ Coded Γ' z.1 z.2 ∧ Γ.Equivalent Γ' := by
  rw [← D6_codes]
  exact gradings_classification (r := .D 0 1) (by omega) D6_mem_list D6_mem_case Γ

/-- The example after (gs:thm:toral): `Γ(0; 2)` is the `ℤ`-grading
`⟨e_1⟩_1 ⊕ ⟨e_2, e_6⟩_2 ⊕ ⟨e_3⟩_3 ⊕ ⟨e_4⟩_4 ⊕ ⟨e_5⟩_5`. -/
theorem D6_grading_two [CharZero K] : ∃ Γ : Grading (famD K 6 0 1).parity ℤ,
    Coded Γ 0 (some 2) ∧ Γ.comp 1 = Submodule.span K {(famD K 6 0 1).vec 1} ∧
      Γ.comp 2 = Submodule.span K {(famD K 6 0 1).vec 2, (famD K 6 0 1).vec 6} ∧
      Γ.comp 3 = Submodule.span K {(famD K 6 0 1).vec 3} ∧
      Γ.comp 4 = Submodule.span K {(famD K 6 0 1).vec 4} ∧
      Γ.comp 5 = Submodule.span K {(famD K 6 0 1).vec 5} := by
  obtain ⟨Γ, h⟩ := (exists_grading_iff (K := K) (r := .D 0 1) (by omega) D6_mem_list (1 : ℤ) 2).2
    ((Case.relXY_iff D6_mem_case _ _).2 (Case.rel_E (by decide)))
  refine ⟨Γ, ⟨1, 2, h, hasCode_zmod (d := 0) (k := 2) (by omega) (by omega) (by omega) (by simp)⟩,
    ?_⟩
  rw [← Set.image_pair]
  simp only [← Set.image_singleton (f := (famD K 6 0 1).vec)]
  refine ⟨h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_,
    h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_⟩ <;>
    interval_cases k <;> simp [deg]

/-- The example after (gs:thm:toral): `Γ(0; 5)` is the `ℤ_6`-grading
`⟨e_1⟩_1 ⊕ ⟨e_2⟩_2 ⊕ ⟨e_3⟩_3 ⊕ ⟨e_4⟩_4 ⊕ ⟨e_5, e_6⟩_5`. -/
theorem D6_grading_five [CharZero K] : ∃ Γ : Grading (famD K 6 0 1).parity (ZMod 6),
    Coded Γ 0 (some 5) ∧ Γ.comp 1 = Submodule.span K {(famD K 6 0 1).vec 1} ∧
      Γ.comp 2 = Submodule.span K {(famD K 6 0 1).vec 2} ∧
      Γ.comp 3 = Submodule.span K {(famD K 6 0 1).vec 3} ∧
      Γ.comp 4 = Submodule.span K {(famD K 6 0 1).vec 4} ∧
      Γ.comp 5 = Submodule.span K {(famD K 6 0 1).vec 5, (famD K 6 0 1).vec 6} := by
  obtain ⟨Γ, h⟩ := (exists_grading_iff (K := K) (r := .D 0 1) (by omega) D6_mem_list
    (1 : ZMod 6) 5).2 ((Case.relXY_iff D6_mem_case _ _).2 (Case.rel_E (by decide)))
  refine ⟨Γ, ⟨1, 5, h, Case.hasCode_top (n := 6) (by omega)⟩, ?_⟩
  rw [← Set.image_pair]
  simp only [← Set.image_singleton (f := (famD K 6 0 1).vec)]
  have key : ∀ k, 1 ≤ k → k ≤ 6 → ∀ g : ZMod 6, deg 6 (1 : ZMod 6) 5 k = g ↔
      (if k = 6 then (5 : ZMod 6) else k) = g := fun k _ _ g => by simp [deg]
  refine ⟨h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_,
    h.comp_eq fun k hk hkn => ?_, h.comp_eq fun k hk hkn => ?_⟩ <;>
    rw [key k hk hkn] <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    interval_cases k <;> decide

/-- The example after (gs:thm:toral): the partitions of the toral gradings of `D^6_{0,1}`. -/
theorem D6_toralCodes : Case.E.toralCodes 6 =
    {(0, some 2), (1, some 1), (2, some 2), (3, some 2), (4, some 2)} := by
  ext ⟨d, o⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨d', hd, hdn, h⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · simp
    · have hdn : d ≤ 4 := hdn
      interval_cases d <;> decide
  · rintro (h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by omega, by omega, by decide⟩
    · exact Or.inr ⟨2, by omega, by omega, by decide⟩
    · exact Or.inr ⟨3, by omega, by omega, by decide⟩
    · exact Or.inr ⟨4, by omega, by omega, by decide⟩

/-- The example after (gs:thm:toral): the toral gradings of `D^6_{0,1}` are `Γ(0; 2)`, `Γ(1; 1)`,
`Γ(2; 2)`, `Γ(3; 2)`, `Γ(4; 2)`. -/
theorem D6_isToral_iff [CharZero K] [IsAlgClosed K] {G : Type*} [AddCommGroup G]
    (Γ : Grading (famD K 6 0 1).parity G) : Γ.IsToral ↔
      ∃ z ∈ ({(0, some 2), (1, some 1), (2, some 2), (3, some 2), (4, some 2)} :
        Set (ℕ × Option ℕ)), ∃ Γ' : Grading (famD K 6 0 1).parity G,
          Coded Γ' z.1 z.2 ∧ Γ.Equivalent Γ' := by
  rw [← D6_toralCodes]
  exact isToral_iff (r := .D 0 1) (by omega) D6_mem_list D6_mem_case Γ

end SFil

end ZinbielGradings
