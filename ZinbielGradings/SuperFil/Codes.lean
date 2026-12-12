import ZinbielGradings.SuperFil.Diagonal

/-!
# The partitions occurring in (gs:thm:main)

The cases (A)–(G) of Theorem (gs:thm:main), the relations between `x = deg e_1` and `y = deg e_n` in
each of them, the lists of partitions, and the combinatorial part of the proof: which partitions are
defined by pairs `(x, y)` satisfying the relations, and how many there are.

A partition is given by its code: `(d, none)` stands for `Γ(d; *)` and `(d, some k)` for `Γ(d; k)`.
-/

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace SFil

open BasisPartition

/-! ### The integers `[s]_d` -/

/-- The integer `[s]_d ∈ {1, …, d}` congruent to `s` modulo `d` (`d ≥ 1`). -/
def br (s d : ℕ) : ℕ := if s % d = 0 then d else s % d

theorem br_spec (s : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1 ≤ br s d ∧ br s d ≤ d ∧ br s d ≡ s [MOD d] := by
  unfold br
  split_ifs with h
  · exact ⟨hd, le_rfl, by simp [Nat.ModEq, h]⟩
  · exact ⟨by omega, (Nat.mod_lt _ hd).le, Nat.mod_modEq _ _⟩

theorem eq_br {s d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (h : k ≡ s [MOD d]) : k = br s d := by
  obtain ⟨h1, h2, h3⟩ := br_spec s (hk.trans hkd)
  exact rep_unique hk hkd h1 h2 (h.trans h3.symm)

/-! ### The cases of (gs:thm:main) -/

/-- The cases (A)–(G) of Theorem (gs:thm:main). -/
inductive Case
  | A | B | C | D | E | F | G

namespace Case

/-- The superalgebras of each case. -/
def members (K : Type*) [Field K] (n : ℕ) : Case → Set (FilName K)
  | A => {.E 0, .A 0, .B 0 0, .C 0 0, .D 0 0}
  | B => {.A 1, .C 1 0}
  | C => {r | r = .B 1 0 ∨ r = .D 1 0 ∨ n = 5 ∧ ∃ α, r = .B 1 α}
  | D => {.E 1, .B 0 1, .C 0 1}
  | E => {.D 0 1}
  | F => {r | r = .B 1 1 ∧ 7 ≤ n}
  | G => {.C 1 1}

/-- The relations (gs:eq:rel) between `x = deg e_1` and `y = deg e_n` in each case (`N = n - 1`). -/
def Rel (n : ℕ) {X : Type*} [AddCommGroup X] (x y : X) : Case → Prop
  | A => True
  | B => y = (n - 2) • x
  | C => y = (n - 3) • x
  | D => 2 • y = (n - 1) • x
  | E => 2 • y = (n - 2) • x
  | F => y = (n - 3) • x ∧ 2 • y = (n - 1) • x
  | G => y = (n - 2) • x ∧ 2 • y = (n - 1) • x

/-- The partitions `Γ(d; *)`, `0 ≤ d ≤ N - 1`. -/
def stars (n : ℕ) : Set (ℕ × Option ℕ) := {c | ∃ d, d ≤ n - 2 ∧ c = (d, none)}

/-- The partitions `Γ(d; k)`, `1 ≤ d ≤ N - 1`, `1 ≤ k ≤ d`, with `P d k`. -/
def pairs (n : ℕ) (P : ℕ → ℕ → Prop) : Set (ℕ × Option ℕ) :=
  {c | ∃ d k, 1 ≤ d ∧ d ≤ n - 2 ∧ 1 ≤ k ∧ k ≤ d ∧ P d k ∧ c = (d, some k)}

/-- The partitions `Γ(0; s)` and `Γ(d; [s]_d)`, `1 ≤ d ≤ N - 1`. -/
def line (n s : ℕ) : Set (ℕ × Option ℕ) :=
  {c | c = (0, some s) ∨ ∃ d, 1 ≤ d ∧ d ≤ n - 2 ∧ c = (d, some (br s d))}

/-- The lists of partitions in (gs:thm:main). -/
def codes (n : ℕ) : Case → Set (ℕ × Option ℕ)
  | A => stars n ∪ pairs n (fun _ _ => True) ∪ {c | ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ c = (0, some k)}
  | B => line n (n - 2)
  | C => line n (n - 3)
  | D => stars n ∪ pairs n (fun d k => 2 * k ≡ n - 1 [MOD d]) ∪
      {c | c = (0, some (n - 1)) ∨ Odd n ∧ c = (0, some ((n - 1) / 2))}
  | E => stars n ∪ pairs n (fun d k => 2 * k ≡ n - 2 [MOD d]) ∪
      {(0, some ((n - 2) / 2)), (0, some (n - 1))}
  | F => {c | ∃ d, d ∣ n - 5 ∧ c = (d, some (br 2 d))}
  | G => {c | ∃ d, d ∣ n - 3 ∧ c = (d, some 1)}

/-- The numerical conditions on `n` in each case. -/
def Bound (n : ℕ) : Case → Prop
  | E => Even n
  | F => 7 ≤ n
  | _ => True

/-! ### Every superalgebra belongs to exactly one case -/

section Members

variable {K : Type*} [Field K] {n : ℕ} {r : FilName K}

theorem exists_mem (hr : r ∈ FilName.list K n) (hn : 5 ≤ n) : ∃ c : Case, r ∈ c.members K n := by
  cases r with
  | E α =>
    rcases FilName.E_mem_list.1 hr with rfl | h
    · exact ⟨A, by simp [members]⟩
    · rw [Set.mem_singleton_iff] at h; subst h
      exact ⟨D, by simp [members]⟩
  | A l =>
    rcases (FilName.A_mem_list.1 hr).2 with rfl | h
    · exact ⟨A, by simp [members]⟩
    · rw [Set.mem_singleton_iff] at h; subst h
      exact ⟨B, by simp [members]⟩
  | B l ω =>
    obtain ⟨hp, h5, h7⟩ := FilName.B_mem_list.1 hr
    by_cases h : n = 5
    · have := h5 h
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_range] at this
      rcases this with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨α, rfl, rfl⟩
      · exact ⟨A, by simp [members]⟩
      · exact ⟨D, by simp [members]⟩
      · exact ⟨C, Or.inr (Or.inr ⟨h, α, rfl⟩)⟩
    · have := h7 h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
      have hn7 : 7 ≤ n := by
        rw [Nat.even_iff] at hp
        omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨A, by simp [members]⟩
      · exact ⟨C, Or.inl rfl⟩
      · exact ⟨D, by simp [members]⟩
      · exact ⟨F, rfl, hn7⟩
  | C l ω =>
    have := (FilName.C_mem_list.1 hr).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A, by simp [members]⟩
    · exact ⟨B, by simp [members]⟩
    · exact ⟨D, by simp [members]⟩
    · exact ⟨G, rfl⟩
  | D l ω =>
    have := (FilName.D_mem_list.1 hr).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨A, by simp [members]⟩
    · exact ⟨C, Or.inr (Or.inl rfl)⟩
    · exact ⟨E, rfl⟩

theorem bound (hr : r ∈ FilName.list K n) {c : Case} (hc : r ∈ c.members K n) : c.Bound n := by
  cases c with
  | E =>
    cases hc
    exact (FilName.D_mem_list.1 hr).1
  | F => exact hc.2
  | _ => trivial

theorem mem_unique {c c' : Case} (hc : r ∈ c.members K n) (hc' : r ∈ c'.members K n) : c = c' := by
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  cases c <;> cases c' <;> first
    | rfl
    | (exfalso
       simp only [members, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hc hc'
       cases r <;> simp_all)

/-- Every filiform superalgebra belongs to exactly one of the cases (A)–(G). -/
theorem existsUnique_mem (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) :
    ∃! c : Case, r ∈ c.members K n := by
  obtain ⟨c, hc⟩ := exists_mem hr hn
  exact ⟨c, hc, fun c' hc' => mem_unique hc' hc⟩

/-- The relations (gs:eq:rel) in the cases (A)–(G); for `B^5_{1,α}` the relation `2y = 4x` follows
from `y = 2x`. -/
theorem relXY_iff {c : Case} (hc : r ∈ c.members K n) {G : Type*} [AddCommGroup G]
    (x y : G) : r.RelXY n x y ↔ c.Rel n x y := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  unfold FilName.RelXY RelXY
  cases c with
  | A =>
    simp only [members, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [FilName.l₁, FilName.l₂, FilName.om, Rel]
  | B =>
    simp only [members, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> simp [FilName.l₁, FilName.l₂, FilName.om, Rel]
  | C =>
    rcases hc with rfl | rfl | ⟨rfl, α, rfl⟩
    · simp [FilName.l₁, FilName.l₂, FilName.om, Rel]
    · simp [FilName.l₁, FilName.l₂, FilName.om, Rel]
    · simp only [FilName.l₁, FilName.l₂, FilName.om, FilName.idx, Rel, ne_eq, not_true_eq_false,
        false_implies, true_and, one_ne_zero, not_false_eq_true, true_implies]
      refine ⟨fun h => h.1, fun h => ⟨h, fun _ => ?_⟩⟩
      rw [h, ← mul_nsmul]
  | D =>
    simp only [members, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp [FilName.l₁, FilName.l₂, FilName.om, FilName.idx, Rel]
  | E =>
    cases hc
    simp [FilName.l₁, FilName.l₂, FilName.om, FilName.idx, Rel]
  | F =>
    obtain ⟨rfl, -⟩ := hc
    simp [FilName.l₁, FilName.l₂, FilName.om, FilName.idx, Rel]
  | G =>
    cases hc
    simp [FilName.l₁, FilName.l₂, FilName.om, FilName.idx, Rel]

end Members

/-! ### Only the listed partitions occur -/

section Occur

variable {n d : ℕ} {o : Option ℕ} {G : Type*} [AddCommGroup G] {x y : G}

/-- The partition defined by `(x, s x)` is `Γ(0; s)` or `Γ(d; [s]_d)`. -/
theorem mem_line {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n - 1) (h : HasCode n x y d o)
    (hxy : y = s • x) : (d, o) ∈ line n s := by
  obtain ⟨k, hk, hsk⟩ := (h.last s hs hsn).1 hxy.symm
  obtain ⟨hk1, hkn, hkd⟩ := h.bound k hk
  rw [Option.mem_def] at hk
  subst hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.modEq_zero_iff] at hsk
    subst hsk
    exact Or.inl rfl
  · exact Or.inr ⟨d, hd, h.d_le, by rw [← eq_br hk1 (hkd (by omega)) hsk.symm]⟩

/-- The partitions defined by the pairs `(x, y)` with `2y = m x`, `m ∈ {N, N - 1}`. -/
theorem mem_of_two {m : ℕ} (hn : 5 ≤ n) (hm : m = n - 1 ∨ m = n - 2) (h : HasCode n x y d o)
    (hxy : 2 • y = m • x) : (d, o) ∈ stars n ∨ (d, o) ∈ pairs n (fun d k => 2 * k ≡ m [MOD d]) ∨
      d = 0 ∧ (o = some (n - 1) ∨ Even m ∧ o = some (m / 2)) := by
  rcases o with _ | k
  · exact Or.inl ⟨d, h.d_le, rfl⟩
  right
  obtain ⟨hk1, hkn, hkd⟩ := h.bound k rfl
  have hy : k • x = y := (h.last k hk1 hkn).2 ⟨k, rfl, Nat.ModEq.refl k⟩
  rw [← hy, ← mul_nsmul', nsmul_eq_nsmul_iff_modEq] at hxy
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · right
    refine ⟨rfl, ?_⟩
    have ho : addOrderOf x = 0 ∨ n - 1 ≤ addOrderOf x := by
      by_contra! hcon
      obtain ⟨h0, h1⟩ := hcon
      have := (h.chain 1 (1 + addOrderOf x) le_rfl (by omega) (by omega) (by omega)).1
        (by rw [add_nsmul, addOrderOf_nsmul_eq_zero, add_zero])
      rw [Nat.modEq_zero_iff] at this
      omega
    by_cases h2 : 2 * k = m
    · exact Or.inr ⟨⟨k, by omega⟩, by rw [← h2, Nat.mul_div_cancel_left _ two_pos]⟩
    · left
      rcases ho with ho | ho
      · rw [ho, Nat.modEq_zero_iff] at hxy
        exact absurd hxy h2
      · rcases lt_or_gt_of_ne h2 with h3 | h3
        · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h3.le).1 hxy)
          omega
        · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h3.le).1 hxy.symm)
          have hk : k = n - 1 := by omega
          rw [hk]
  · left
    rw [Fil.order_of_hasCode h hd] at hxy
    exact ⟨d, k, hd, h.d_le, hk1, hkd (by omega), hxy, rfl⟩

/-- The order of `x` divides `t` if `t x = 0`, `1 ≤ t ≤ N - 1`. -/
theorem dvd_of_nsmul {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n - 2) (h : HasCode n x y d o)
    (hx : t • x = 0) : 1 ≤ d ∧ d ∣ t := by
  have h1 := (h.chain 1 (1 + t) le_rfl (by omega) (by omega) (by omega)).1
    (by rw [add_nsmul, hx, add_zero])
  have h2 : d ∣ t := by
    have := (Nat.modEq_iff_dvd' (by omega)).1 h1
    rwa [Nat.add_sub_cancel_left] at this
  exact ⟨Nat.pos_of_dvd_of_pos h2 ht, h2⟩

/-- The partition defined by a pair `(x, y)` satisfying the relations is in the list. -/
theorem mem_codes (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) (hxy : c.Rel n x y)
    (h : HasCode n x y d o) : (d, o) ∈ c.codes n := by
  cases c with
  | A =>
    rcases o with _ | k
    · exact Or.inl (Or.inl ⟨d, h.d_le, rfl⟩)
    · obtain ⟨hk1, hkn, hkd⟩ := h.bound k rfl
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inr ⟨k, hk1, hkn, rfl⟩
      · exact Or.inl (Or.inr ⟨d, k, hd, h.d_le, hk1, hkd (by omega), trivial, rfl⟩)
  | B => exact mem_line (by omega) (by omega) h hxy
  | C => exact mem_line (by omega) (by omega) h hxy
  | D =>
    rcases mem_of_two hn (Or.inl rfl) h hxy with h1 | h1 | ⟨rfl, rfl | ⟨h1, rfl⟩⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨?_, rfl⟩)
      rw [Nat.even_iff] at h1
      rw [Nat.odd_iff]
      omega
  | E =>
    rcases mem_of_two hn (Or.inr rfl) h hxy with h1 | h1 | ⟨rfl, rfl | ⟨h1, rfl⟩⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  | F =>
    have hn7 : 7 ≤ n := hc
    obtain ⟨h1, h2⟩ := hxy
    have h0 : (n - 5) • x = 0 := by
      rw [h1, ← mul_nsmul', show 2 * (n - 3) = n - 5 + (n - 1) by omega, add_nsmul] at h2
      exact add_eq_right.1 h2
    obtain ⟨hd, hdvd⟩ := dvd_of_nsmul (by omega) (by omega) h h0
    rcases mem_line (by omega) (by omega) h h1 with h3 | ⟨d', -, -, h3⟩
    · rw [Prod.mk.injEq] at h3; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      refine ⟨d, hdvd, ?_⟩
      obtain ⟨b1, b2, b3⟩ := br_spec (n - 3) hd
      have h4 : n - 3 ≡ 2 [MOD d] := by
        rw [show n - 3 = n - 5 + 2 by omega]
        simpa using (Nat.modEq_zero_iff_dvd.2 hdvd).add_right 2
      rw [eq_br b1 b2 (b3.trans h4)]
  | G =>
    obtain ⟨h1, h2⟩ := hxy
    have h0 : (n - 3) • x = 0 := by
      rw [h1, ← mul_nsmul', show 2 * (n - 2) = n - 3 + (n - 1) by omega, add_nsmul] at h2
      exact add_eq_right.1 h2
    obtain ⟨hd, hdvd⟩ := dvd_of_nsmul (by omega) (by omega) h h0
    rcases mem_line (by omega) (by omega) h h1 with h3 | ⟨d', -, -, h3⟩
    · rw [Prod.mk.injEq] at h3; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      refine ⟨d, hdvd, ?_⟩
      obtain ⟨b1, b2, b3⟩ := br_spec (n - 2) hd
      rw [← rep_unique le_rfl hd b1 b2 ?_]
      refine Nat.ModEq.symm (b3.trans ?_)
      rw [show n - 2 = n - 3 + 1 by omega]
      simpa using (Nat.modEq_zero_iff_dvd.2 hdvd).add_right 1

end Occur

/-! ### All listed partitions occur -/

section Realize

variable {n : ℕ}

/-- The realization (R1): `G = ℤ_d × ℤ`, `x = (1, 0)`, `y = (0, 1)` gives `Γ(d; *)`. -/
theorem hasCode_R1 {d : ℕ} (hd : d ≤ n - 2) :
    HasCode n ((1 : ZMod d), (0 : ℤ)) (0, 1) d none := by
  refine Fil.hasCode_none hd ?_ fun i _ _ h => ?_
  · rw [Prod.addOrderOf]
    simp [ZMod.addOrderOf_one]
  · have := congrArg Prod.snd h
    simp at this

/-- The realization (R3) for even `m`: `G = ℤ_d × ℤ_2`, `x = (1, 0)`, `y = (m/2, 1)` gives
`Γ(d; *)`. -/
theorem hasCode_R3 {d : ℕ} (hd : d ≤ n - 2) (a : ZMod d) :
    HasCode n ((1 : ZMod d), (0 : ZMod 2)) (a, 1) d none := by
  refine Fil.hasCode_none hd ?_ fun i _ _ h => ?_
  · rw [Prod.addOrderOf]
    simp [ZMod.addOrderOf_one]
  · have := congrArg Prod.snd h
    simp at this

theorem rel_R3 {m d : ℕ} (hm : Even m) :
    2 • (((m / 2 : ℕ) : ZMod d), (1 : ZMod 2)) = m • ((1 : ZMod d), (0 : ZMod 2)) := by
  obtain ⟨q, rfl⟩ := hm
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_mk]
    rw [nsmul_one, nsmul_eq_mul, ← Nat.cast_mul, show 2 * ((q + q) / 2) = q + q by omega]
  · simp only [Prod.smul_mk, smul_zero]
    decide

/-- The realization of `Γ(0; N)` for `2y = (N-1)x`: `G = ℤ_n`, `x = 1`, `y = N`. -/
theorem hasCode_top (hn : 2 ≤ n) :
    HasCode n (1 : ZMod n) ((n - 1 : ℕ) : ZMod n) 0 (some (n - 1)) := by
  refine .of_some (Nat.zero_le _) (fun i j hi hin hj hjn => ?_) (by omega) le_rfl (by simp)
    (nsmul_one _)
  rw [natCast_chain, Nat.modEq_zero_iff]
  exact ⟨fun h => rep_unique hi (by omega) hj (by omega) h, fun h => h ▸ Nat.ModEq.refl _⟩

theorem rel_nsmul {d k t : ℕ} (h : k ≡ t [MOD d]) : (k : ZMod d) = t • (1 : ZMod d) := by
  rw [nsmul_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

theorem rel_two {d k t : ℕ} (h : 2 * k ≡ t [MOD d]) : 2 • (k : ZMod d) = t • (1 : ZMod d) := by
  rw [← rel_nsmul h, nsmul_eq_mul]
  push_cast
  rfl

theorem rel_D {G : Type*} [AddCommGroup G] {x y : G} (h : 2 • y = (n - 1) • x) :
    Rel n x y D := h

theorem rel_E {G : Type*} [AddCommGroup G] {x y : G} (h : 2 • y = (n - 2) • x) :
    Rel n x y E := h

/-- Every partition of the list is defined by a pair `(x, y)` satisfying the relations. -/
theorem exists_of_mem_codes (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) {d : ℕ} {o : Option ℕ}
    (h : (d, o) ∈ c.codes n) : ∃ (G : Type) (_ : AddCommGroup G) (x y : G), c.Rel n x y ∧
      HasCode n x y d o := by
  have hline : ∀ s, 1 ≤ s → s ≤ n - 1 → (d, o) ∈ line n s →
      ∃ k : ℕ, (k : ZMod d) = s • (1 : ZMod d) ∧ HasCode n (1 : ZMod d) (k : ZMod d) d o := by
    rintro s hs hsn (h | ⟨d', hd, hdn, h⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨s, rel_nsmul (Nat.ModEq.refl _), hasCode_zmod (Nat.zero_le _) hs hsn (by simp)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨b1, b2, b3⟩ := br_spec s hd
      exact ⟨_, rel_nsmul b3, hasCode_zmod hdn b1 (by omega) fun _ => b2⟩
  cases c with
  | A =>
    rcases h with (⟨d', hd, h⟩ | ⟨d', k, hd, hdn, hk, hkd, -, h⟩) | ⟨k, hk, hkn, h⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨_, _, _, _, trivial, hasCode_R1 hd⟩
    · exact ⟨_, _, _, _, trivial, hasCode_zmod hdn hk (by omega) fun _ => hkd⟩
    · exact ⟨_, _, _, _, trivial, hasCode_zmod (Nat.zero_le _) hk hkn (by simp)⟩
  | B =>
    obtain ⟨k, h1, h2⟩ := hline _ (by omega) (by omega) h
    exact ⟨_, _, _, _, h1, h2⟩
  | C =>
    obtain ⟨k, h1, h2⟩ := hline _ (by omega) (by omega) h
    exact ⟨_, _, _, _, h1, h2⟩
  | D =>
    rcases h with (⟨d', hd, h⟩ | ⟨d', k, hd, hdn, hk, hkd, h2, h⟩) | h | ⟨hodd, h⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · rcases Nat.even_or_odd n with he | ho
      · refine ⟨ZMod (2 * d), _, 2 • 1, (n - 1) • 1, ?_, Fil.hasCode_double he (by omega) hd
          (ZMod.addOrderOf_one _) rfl rfl⟩
        change 2 • (n - 1) • (1 : ZMod (2 * d)) = (n - 1) • 2 • 1
        exact nsmul_left_comm _ _ _
      · exact ⟨_, _, _, _, rel_D (rel_R3 (by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega)),
          hasCode_R3 hd _⟩
    · exact ⟨_, _, _, _, rel_D (rel_two h2), hasCode_zmod hdn hk (by omega) fun _ => hkd⟩
    · refine ⟨ZMod (n - 1), _, 1, 0, ?_, Fil.hasCode_order_pred (by omega)
        (ZMod.addOrderOf_one _) rfl⟩
      change 2 • (0 : ZMod (n - 1)) = (n - 1) • 1
      rw [smul_zero, nsmul_one, ZMod.natCast_self]
    · rw [Nat.odd_iff] at hodd
      exact ⟨_, _, _, _, rel_D (rel_two (k := (n - 1) / 2)
        (by rw [show 2 * ((n - 1) / 2) = n - 1 by omega])),
        hasCode_zmod (Nat.zero_le _) (by omega) (by omega) (by simp)⟩
  | E =>
    have he : n % 2 = 0 := Nat.even_iff.1 hc
    rcases h with (⟨d', hd, h⟩ | ⟨d', k, hd, hdn, hk, hkd, h2, h⟩) | h | h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨_, _, _, _, rel_E (rel_R3 (by rw [Nat.even_iff]; omega)), hasCode_R3 hd _⟩
    · exact ⟨_, _, _, _, rel_E (rel_two h2), hasCode_zmod hdn hk (by omega) fun _ => hkd⟩
    · exact ⟨_, _, _, _, rel_E (rel_two (k := (n - 2) / 2)
        (by rw [show 2 * ((n - 2) / 2) = n - 2 by omega])),
        hasCode_zmod (Nat.zero_le _) (by omega) (by omega) (by simp)⟩
    · refine ⟨_, _, _, _, rel_E (rel_two (k := n - 1) ?_), hasCode_top (by omega)⟩
      rw [show 2 * (n - 1) = n + (n - 2) by omega]
      exact Nat.add_modEq_left
  | F =>
    have hn7 : 7 ≤ n := hc
    obtain ⟨d', hd, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hd0 := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdn := Nat.le_of_dvd (by omega) hd
    obtain ⟨b1, b2, b3⟩ := br_spec 2 hd0
    have hz := Nat.modEq_zero_iff_dvd.2 hd
    refine ⟨_, _, _, _, ⟨rel_nsmul (b3.trans ?_), rel_two ((b3.mul_left 2).trans ?_)⟩,
      hasCode_zmod (by omega) b1 (by omega) fun _ => b2⟩
    · rw [show n - 3 = n - 5 + 2 by omega]
      simpa using (hz.add_right 2).symm
    · rw [show n - 1 = n - 5 + 2 * 2 by omega]
      simpa using (hz.add_right 4).symm
  | G =>
    obtain ⟨d', hd, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hd0 := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdn := Nat.le_of_dvd (by omega) hd
    have hz := Nat.modEq_zero_iff_dvd.2 hd
    refine ⟨_, _, _, _, ⟨rel_nsmul ?_, rel_two ?_⟩,
      hasCode_zmod (by omega) le_rfl (by omega) fun _ => hd0⟩
    · rw [show n - 2 = n - 3 + 1 by omega]
      simpa using (hz.add_right 1).symm
    · rw [show n - 1 = n - 3 + 2 * 1 by omega]
      simpa using (hz.add_right 2).symm

end Realize

/-! ### The number of classes -/

section Count

variable {n : ℕ}

theorem ncard_fst {ι : Type*} (s : Set ι) (f : ι → ℕ × Option ℕ) (hf : Function.Injective f) :
    {c | ∃ d, d ∈ s ∧ c = f d}.ncard = s.ncard := by
  have : {c | ∃ d, d ∈ s ∧ c = f d} = f '' s := by
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
  rw [this, Set.ncard_image_of_injective _ hf]

theorem ncard_Iic (m : ℕ) : (Set.Iic m).ncard = m + 1 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iic, Nat.card_Iic]

theorem ncard_Icc (m : ℕ) : (Set.Icc 1 m).ncard = m := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]
  omega

theorem ncard_stars (hn : 5 ≤ n) : (stars n).ncard = n - 1 := by
  have := ncard_fst (Set.Iic (n - 2)) (fun d => (d, (none : Option ℕ)))
    fun a b h => (Prod.mk.inj h).1
  rw [ncard_Iic] at this
  exact this.trans (by omega)

theorem ncard_line (hn : 5 ≤ n) (s : ℕ) : (line n s).ncard = n - 1 := by
  have := ncard_fst (Set.Iic (n - 2))
    (fun d => (d, if d = 0 then some s else some (br s d))) fun a b h => (Prod.mk.inj h).1
  rw [ncard_Iic] at this
  rw [← (by omega : n - 2 + 1 = n - 1), ← this]
  congr 1
  ext c
  constructor
  · rintro (rfl | ⟨d, hd, hdn, rfl⟩)
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · exact ⟨d, hdn, by rw [ite_eq_right (by omega)]⟩
  · rintro ⟨d, hdn, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Or.inl (by simp)
    · exact Or.inr ⟨d, hd, hdn, by rw [ite_eq_right (by omega)]⟩

theorem ncard_pairs (n : ℕ) (P : ℕ → ℕ → Prop) : (pairs n P).Finite ∧ (pairs n P).ncard =
    ∑ d ∈ Finset.range (n - 2), Nat.card {k : Fin (d + 1) // P (d + 1) ((k : ℕ) + 1)} := by
  let f : (Σ d : Fin (n - 2), {k : Fin ((d : ℕ) + 1) // P ((d : ℕ) + 1) ((k : ℕ) + 1)}) →
      pairs n P := fun i => ⟨((i.1 : ℕ) + 1, some ((i.2.1 : ℕ) + 1)),
    (i.1 : ℕ) + 1, (i.2.1 : ℕ) + 1, by omega, by omega, by omega, by omega, i.2.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨d, hd⟩, ⟨k, hk⟩, h⟩ ⟨⟨d', hd'⟩, ⟨k', hk'⟩, h'⟩ he
      have := congrArg Subtype.val he
      simp only [f, Prod.mk.injEq, Option.some.injEq, Nat.add_right_cancel_iff] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · rintro ⟨_, d, k, hd, hdn, hk, hkd, h, rfl⟩
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
      exact ⟨⟨⟨d, by omega⟩, ⟨k, Nat.lt_of_succ_le hkd⟩, h⟩, rfl⟩
  have e := Equiv.ofBijective f hf
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma, Finset.sum_range]

theorem finite_stars (hn : 5 ≤ n) : (stars n).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_stars hn]; omega)

theorem finite_line (hn : 5 ≤ n) (s : ℕ) : (line n s).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_line hn]; omega)

theorem ncard_union {P : ℕ → ℕ → Prop} (hn : 5 ≤ n) {S : Set (ℕ × Option ℕ)} (hS : S.Finite)
    (h0 : ∀ c ∈ S, ∃ k, c = (0, some k)) :
    (stars n ∪ pairs n P ∪ S).Finite ∧
      (stars n ∪ pairs n P ∪ S).ncard = (n - 1) + (pairs n P).ncard + S.ncard := by
  have hp := (ncard_pairs n P).1
  have h1 : Disjoint (stars n) (pairs n P) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨d, -, rfl⟩ ⟨d', k, -, -, -, -, -, h⟩
    simp at h
  have h2 : Disjoint (stars n ∪ pairs n P) S := by
    refine Set.disjoint_left.2 ?_
    rintro _ (⟨d, -, rfl⟩ | ⟨d, k, hd, -, -, -, -, rfl⟩) h
    · obtain ⟨k, h⟩ := h0 _ h
      simp at h
    · obtain ⟨k', h⟩ := h0 _ h
      rw [Prod.mk.injEq] at h
      omega
  refine ⟨((finite_stars hn).union hp).union hS, ?_⟩
  rw [Set.ncard_union_eq h2 ((finite_stars hn).union hp) hS,
    Set.ncard_union_eq h1 (finite_stars hn) hp, ncard_stars hn]

theorem ncard_codes_A (hn : 5 ≤ n) : (codes n A).ncard = (n - 1) * (n + 2) / 2 := by
  have h1 : {c : ℕ × Option ℕ | ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ c = (0, some k)}.ncard = n - 1 := by
    have := ncard_fst (Set.Icc 1 (n - 1)) (fun k => ((0 : ℕ), some k))
      fun a b h => Option.some.inj (Prod.mk.inj h).2
    rw [ncard_Icc] at this
    simp only [Set.mem_Icc, and_assoc] at this
    exact this
  rw [codes, (ncard_union hn (Set.finite_of_ncard_ne_zero (by rw [h1]; omega)) ?_).2, h1,
    (ncard_pairs n _).2]
  · have h2 : ∀ d, Nat.card {k : Fin (d + 1) // True} = d + 1 := fun d => by simp
    simp only [h2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h3 : (∑ d ∈ Finset.range m, (d + 1)) * 2 = m * (m + 1) := by
      clear h1 hn
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    simp only [Nat.add_sub_cancel]
    rw [show m + 2 - 1 = m + 1 by omega]
    have h4 : (m + 1) * (m + 2 + 2) = m * (m + 1) + 4 * (m + 1) := by ring
    omega
  · rintro _ ⟨k, -, -, rfl⟩
    exact ⟨k, rfl⟩

theorem ncard_codes_B (hn : 5 ≤ n) : (codes n B).ncard = n - 1 := ncard_line hn _

theorem ncard_codes_C (hn : 5 ≤ n) : (codes n C).ncard = n - 1 := ncard_line hn _

theorem ncard_codes_D_even (hn : 5 ≤ n) (he : Even n) :
    (codes n D).ncard = (3 * n - 2) / 2 := by
  have h1 : {c : ℕ × Option ℕ | c = (0, some (n - 1)) ∨ Odd n ∧ c = (0, some ((n - 1) / 2))} =
      {(0, some (n - 1))} := by
    ext c
    simp [Nat.not_odd_iff_even.2 he]
  rw [codes, h1, (ncard_union hn (Set.finite_singleton _) ?_).2, Set.ncard_singleton,
    (ncard_pairs n _).2]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 2 := by
      rw [Nat.even_iff] at he
      exact ⟨(n - 2) / 2, by omega⟩
    rw [show 2 * q + 2 - 2 = 2 * q by omega,
      sum_card_odd (M := 2 * q + 2 - 1) ⟨q, by omega⟩ q]
    omega
  · rintro _ rfl
    exact ⟨_, rfl⟩

theorem ncard_pair {a b : ℕ} (h : a ≠ b) :
    ({(0, some a), (0, some b)} : Set (ℕ × Option ℕ)).ncard = 2 :=
  Set.ncard_pair (by simpa using h)

theorem ncard_codes_D_odd (hn : 5 ≤ n) (ho : Odd n) :
    (codes n D).ncard = 5 * (n - 1) / 2 := by
  have h1 : {c : ℕ × Option ℕ | c = (0, some (n - 1)) ∨ Odd n ∧ c = (0, some ((n - 1) / 2))} =
      {(0, some (n - 1)), (0, some ((n - 1) / 2))} := by
    ext c
    simp [ho]
  rw [codes, h1, (ncard_union hn (Set.toFinite _) ?_).2, ncard_pair (by omega),
    (ncard_pairs n _).2]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 3 := by
      rw [Nat.odd_iff] at ho
      exact ⟨(n - 3) / 2, by omega⟩
    rw [show 2 * q + 3 - 2 = 2 * q + 1 by omega,
      sum_card_even (M := 2 * q + 3 - 1) ⟨q + 1, by omega⟩ q]
    omega
  · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩

theorem ncard_codes_E (hn : 5 ≤ n) (he : Even n) : (codes n E).ncard = (5 * n - 4) / 2 := by
  rw [codes, (ncard_union hn (Set.toFinite _) ?_).2, ncard_pair (by omega), (ncard_pairs n _).2]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 4 := by
      rw [Nat.even_iff] at he
      exact ⟨(n - 4) / 2, by omega⟩
    have hM : Even (2 * q + 4 - 2) := ⟨q + 1, by omega⟩
    rw [show Finset.range (2 * q + 4 - 2) = Finset.range (2 * q + 1 + 1) by congr 1; ,
      Finset.sum_range_succ, sum_card_even hM q,
      card_even_even (by omega) ⟨q + 1, by omega⟩ hM]
    omega
  · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩

theorem ncard_divisors {m : ℕ} (hm : 1 ≤ m) (f : ℕ → Option ℕ) :
    {c : ℕ × Option ℕ | ∃ d, d ∣ m ∧ c = (d, f d)}.ncard = m.divisors.card := by
  have := ncard_fst (m.divisors : Set ℕ) (fun d => (d, f d)) fun a b h => (Prod.mk.inj h).1
  rw [Set.ncard_coe_finset] at this
  rw [← this]
  congr 1
  ext c
  simp [Nat.mem_divisors, show m ≠ 0 by omega]

/-- The number of classes in the case (F) is `τ(n - 5)`. -/
theorem ncard_codes_F (hn : 7 ≤ n) : (codes n F).ncard = (n - 5).divisors.card :=
  ncard_divisors (by omega) _

/-- The number of classes in the case (G) is `τ(n - 3)`. -/
theorem ncard_codes_G (hn : 5 ≤ n) : (codes n G).ncard = (n - 3).divisors.card :=
  ncard_divisors (by omega) _

theorem finite_codes (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) : (c.codes n).Finite := by
  refine Set.finite_of_ncard_ne_zero ?_
  cases c with
  | A =>
    rw [ncard_codes_A hn]
    have : 4 * 7 ≤ (n - 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  | B => rw [ncard_codes_B hn]; omega
  | C => rw [ncard_codes_C hn]; omega
  | D =>
    rcases Nat.even_or_odd n with h | h
    · rw [ncard_codes_D_even hn h]; omega
    · rw [ncard_codes_D_odd hn h]; omega
  | E => rw [ncard_codes_E hn hc]; omega
  | F =>
    have hn7 : 7 ≤ n := hc
    rw [ncard_codes_F hn7]
    exact (Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩).ne'
  | G =>
    rw [ncard_codes_G hn]
    exact (Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩).ne'

end Count

/-! ### The partitions of the toral gradings -/

section Toral

variable {n : ℕ}

/-- The partitions of the toral gradings in (gs:thm:toral): all of them in the cases (A)–(C) and in
the case (D) for even `n`; `Γ(0; N/2)`, `Γ(d; [N/2]_d)` in the case (D) for odd `n`;
`Γ(0; (N-1)/2)`, `Γ(d; [(N-1)/2]_d)` in the case (E); only the trivial grading `Γ(1; 1)` in the
cases (F), (G). -/
def toralCodes (n : ℕ) : Case → Set (ℕ × Option ℕ)
  | D => {c | Even n ∧ c ∈ codes n D ∨ Odd n ∧ c ∈ line n ((n - 1) / 2)}
  | E => line n ((n - 2) / 2)
  | F => {(1, some 1)}
  | G => {(1, some 1)}
  | c => codes n c

theorem toralCodes_D_even (he : Even n) : toralCodes n D = codes n D := by
  ext c
  simp [toralCodes, he, Nat.not_odd_iff_even.2 he]

theorem toralCodes_D_odd (ho : Odd n) : toralCodes n D = line n ((n - 1) / 2) := by
  ext c
  simp [toralCodes, ho, Nat.not_even_iff_odd.2 ho]

theorem toralCodes_subset (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) :
    c.toralCodes n ⊆ c.codes n := by
  cases c with
  | D =>
    rcases Nat.even_or_odd n with he | ho
    · rw [toralCodes_D_even he]
    · rw [toralCodes_D_odd ho]
      rw [Nat.odd_iff] at ho
      rintro _ (rfl | ⟨d, hd, hdn, rfl⟩)
      · exact Or.inr (Or.inr ⟨Nat.odd_iff.2 ho, rfl⟩)
      · obtain ⟨b1, b2, b3⟩ := br_spec ((n - 1) / 2) hd
        refine Or.inl (Or.inr ⟨d, _, hd, hdn, b1, b2, ?_, rfl⟩)
        have := b3.mul_left 2
        rwa [show 2 * ((n - 1) / 2) = n - 1 by omega] at this
  | E =>
    have he : n % 2 = 0 := Nat.even_iff.1 hc
    rintro _ (rfl | ⟨d, hd, hdn, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨b1, b2, b3⟩ := br_spec ((n - 2) / 2) hd
      refine Or.inl (Or.inr ⟨d, _, hd, hdn, b1, b2, ?_, rfl⟩)
      have := b3.mul_left 2
      rwa [show 2 * ((n - 2) / 2) = n - 2 by omega] at this
  | F =>
    rintro _ rfl
    exact ⟨1, one_dvd _, by simp [br]⟩
  | G =>
    rintro _ rfl
    exact ⟨1, one_dvd _, rfl⟩
  | _ => exact subset_rfl

theorem ncard_not_toral (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) :
    (c.codes n \ c.toralCodes n).ncard = (c.codes n).ncard - (c.toralCodes n).ncard :=
  Set.ncard_sdiff (toralCodes_subset hn hc) ((finite_codes hn hc).subset (toralCodes_subset hn hc))

/-- The case (D) for odd `n`: `n - 1` toral and `3(n-1)/2` non-toral classes. -/
theorem ncard_toral_D_odd (hn : 5 ≤ n) (ho : Odd n) : (toralCodes n D).ncard = n - 1 ∧
    (codes n D \ toralCodes n D).ncard = 3 * (n - 1) / 2 := by
  have h : (toralCodes n D).ncard = n - 1 := by rw [toralCodes_D_odd ho, ncard_line hn]
  refine ⟨h, ?_⟩
  rw [ncard_not_toral (c := D) hn trivial, h, ncard_codes_D_odd hn ho]
  rw [Nat.odd_iff] at ho
  omega

/-- The case (E): `n - 1` toral and `(3n-2)/2` non-toral classes. -/
theorem ncard_toral_E (hn : 5 ≤ n) (he : Even n) : (toralCodes n E).ncard = n - 1 ∧
    (codes n E \ toralCodes n E).ncard = (3 * n - 2) / 2 := by
  have h : (toralCodes n E).ncard = n - 1 := ncard_line hn _
  refine ⟨h, ?_⟩
  rw [ncard_not_toral (c := E) hn he, h, ncard_codes_E hn he]
  rw [Nat.even_iff] at he
  omega

/-- The case (F): one toral class and `τ(n-5) - 1` non-toral classes. -/
theorem ncard_toral_F (hn : 7 ≤ n) : (toralCodes n F).ncard = 1 ∧
    (codes n F \ toralCodes n F).ncard = (n - 5).divisors.card - 1 := by
  have h : (toralCodes n F).ncard = 1 := Set.ncard_singleton _
  exact ⟨h, by rw [ncard_not_toral (c := F) (by omega) hn, h, ncard_codes_F hn]⟩

/-- The case (G): one toral class and `τ(n-3) - 1` non-toral classes. -/
theorem ncard_toral_G (hn : 5 ≤ n) : (toralCodes n G).ncard = 1 ∧
    (codes n G \ toralCodes n G).ncard = (n - 3).divisors.card - 1 := by
  have h : (toralCodes n G).ncard = 1 := Set.ncard_singleton _
  exact ⟨h, by rw [ncard_not_toral (c := G) hn trivial, h, ncard_codes_G hn]⟩

end Toral

end Case

end SFil

end ZinbielGradings
