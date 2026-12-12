import ZinbielGradings.SuperFil.Codes

/-!
# Gradings of the filiform Zinbiel superalgebras (Section 5.7)

Theorem (gs:thm:main).  A grading is identified with its partition of the basis: `Coded Γ d none`
means that `Γ` is a diagonal grading with the partition `Γ(d; *)`, and `Coded Γ d (some k)` that its
partition is `Γ(d; k)`.  The superalgebras are listed in `Case.members`, the partitions in
`Case.codes`, and the numbers of classes are computed in `Case.ncard_codes_A`, …,
`Case.ncard_codes_G`. -/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace SFil

open BasisPartition

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {r : FilName K} {c : Case} {G H : Type*}
  [AddCommGroup G] [AddCommGroup H]

theorem Coded.isDiagonal {Γ : Grading (r.table n).parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) : Γ.IsDiagonal (r.table n).e := by
  obtain ⟨x, y, h, -⟩ := h
  exact h.isDiagonal

/-- The partition of a diagonal grading belongs to the list of (gs:thm:main). -/
theorem Coded.mem_codes (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {Γ : Grading (r.table n).parity G} {d : ℕ} {o : Option ℕ} (h : Coded Γ d o) :
    (d, o) ∈ c.codes n := by
  obtain ⟨x, y, h, ho⟩ := h
  exact Case.mem_codes hn (Case.bound hr hc) ((Case.relXY_iff hc x y).1 (h.relXY hn hr)) ho

/-- Every grading is equivalent to a diagonal grading with the partition `Γ(d; *)` or `Γ(d; k)`. -/
theorem exists_coded (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (Γ : Grading (r.table n).parity G) :
    ∃ (Γ' : Grading (r.table n).parity G) (d : ℕ) (o : Option ℕ), Γ.Equivalent Γ' ∧
      Coded Γ' d o := by
  obtain ⟨φ, hφ, x, y, -, -, h1, h2, -, -⟩ := exists_normal_form hn hr Γ
  obtain ⟨x, y, h3⟩ := hasDegrees_of_isDiagonal hn hr h2
  obtain ⟨d, o, h4⟩ := h3.exists_coded
  exact ⟨_, d, o, h1, h4⟩

/-- Theorem (gs:thm:main): let `Z` be a filiform superalgebra belonging to the case `c`. Every
abelian group grading of `Z` is equivalent to a diagonal grading with exactly one of the partitions
of the list `c.codes n`. -/
theorem gradings_classification (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    (Γ : Grading (r.table n).parity G) :
    ∃! z : ℕ × Option ℕ, z ∈ c.codes n ∧ ∃ Γ' : Grading (r.table n).parity G,
      Γ'.IsDiagonal (r.table n).e ∧ Coded Γ' z.1 z.2 ∧ Γ.Equivalent Γ' := by
  obtain ⟨Γ', d, o, h1, h2⟩ := exists_coded hn hr Γ
  refine ⟨(d, o), ⟨h2.mem_codes hn hr hc, Γ', h2.isDiagonal, h2, h1⟩, ?_⟩
  rintro ⟨d', o'⟩ ⟨-, Γ'', -, h3, h4⟩
  obtain ⟨rfl, rfl⟩ := (h3.equivalent_iff hn hr h2).1 (h4.symm.trans h1)
  rfl

/-- Theorem (gs:thm:main): all partitions of the list are partitions of gradings of `Z`. -/
theorem exists_grading_of_mem_codes (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (hc : r ∈ c.members K n) {z : ℕ × Option ℕ} (hz : z ∈ c.codes n) :
    ∃ (G : Type) (_ : AddCommGroup G) (Γ : Grading (r.table n).parity G),
      Γ.IsDiagonal (r.table n).e ∧ Coded Γ z.1 z.2 := by
  obtain ⟨G, _, x, y, hxy, ho⟩ := Case.exists_of_mem_codes hn (Case.bound hr hc) hz
  obtain ⟨Γ, hΓ⟩ := (exists_grading_iff hn hr x y).2 ((Case.relXY_iff hc x y).2 hxy)
  exact ⟨G, _, Γ, hΓ.isDiagonal, x, y, hΓ, ho⟩

/-- Theorem (gs:thm:main): two gradings with partitions `z`, `z'` are equivalent iff `z = z'`. -/
theorem equivalent_iff_code (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} {Γ' : Grading (r.table n).parity H} {z z' : ℕ × Option ℕ}
    (h : Coded Γ z.1 z.2) (h' : Coded Γ' z'.1 z'.2) : Γ.Equivalent Γ' ↔ z = z' := by
  rw [h.equivalent_iff hn hr h', Prod.ext_iff]

/-- The trivial grading is `Γ(1; 1)`. -/
theorem coded_one_iff (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {Γ : Grading (r.table n).parity G} : Coded Γ 1 (some 1) ↔ ∃ g, Γ.comp g = ⊤ := by
  constructor
  · rintro ⟨x, y, h, ho⟩
    have h1 := Fil.order_of_hasCode ho le_rfl
    rw [AddMonoid.addOrderOf_eq_one_iff] at h1
    have h2 := (ho.last 1 le_rfl (by omega)).2 ⟨1, rfl, Nat.ModEq.refl 1⟩
    subst h1
    rw [smul_zero] at h2
    subst h2
    refine ⟨0, ?_⟩
    rw [h.comp_eq (S := Set.Icc 1 n) fun k hk hkn =>
      ⟨fun _ => ⟨hk, hkn⟩, fun _ => by simp [deg]⟩, Table.span_vec_eq_top]
  · rintro ⟨g, hg⟩
    have hm : ∀ v, v ∈ Γ.comp g := fun v => by rw [hg]; trivial
    obtain ⟨h, -⟩ := degrees_of_homogeneous hn hr (hm ((r.table n).vec 1)) (hm _)
    have h2 := h 2 (by omega) (by omega)
    rw [deg_of_lt _ _ (by omega)] at h2
    have h3 := Γ.isGrading.degree_unique (vec_ne_zero (by omega) (by omega)) h2 (hm _)
    rw [two_nsmul] at h3
    obtain rfl := add_eq_right.1 h3
    exact ⟨0, 0, h, Fil.hasCode_some (by omega) (by simp) le_rfl (by omega) (by simp) (by simp)⟩

end SFil

end ZinbielGradings
