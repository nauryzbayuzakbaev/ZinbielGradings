import Mathlib

/-!
# Partitions of the basis of a filiform algebra

Let `x`, `y` be elements of an abelian group and let `e_1, …, e_n` have the degrees
`deg e_k = k x` for `k ≤ n - 1` and `deg e_n = y`. The partition of the basis into homogeneous parts
is described by a *code* `(d, o)`: the vectors `e_1, …, e_{n-1}` are split into the residue classes
modulo `d` (into single vectors if `d = 0`), and `e_n` is alone (`o = none`) or belongs to the class
of `e_k` (`o = some k`). This is the combinatorial part of (g:lem:F1hom), (g:lem:F2hom),
(g:lem:F3hom), (g:thm:F1), (g:thm:F2), (g:thm:F3) and (g:cor:F3count).
-/

namespace ZinbielGradings

namespace BasisPartition

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The degrees `deg e_k = k x` for `k ≠ n`, and `deg e_n = y`. -/
def deg (n : ℕ) (x y : G) (k : ℕ) : G := if k = n then y else k • x

theorem deg_last (n : ℕ) (x y : G) : deg n x y n = y := by simp [deg]

theorem deg_of_lt {n k : ℕ} (x y : G) (h : k < n) : deg n x y k = k • x := by
  simp [deg, h.ne]

/-- The partition of `e_1, …, e_n` given by the degrees `k x` and `y` has the code `(d, o)`. -/
structure HasCode (n : ℕ) (x y : G) (d : ℕ) (o : Option ℕ) : Prop where
  d_le : d ≤ n - 2
  chain : ∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i • x = j • x ↔ i ≡ j [MOD d])
  last : ∀ i, 1 ≤ i → i ≤ n - 1 → (i • x = y ↔ ∃ k ∈ o, i ≡ k [MOD d])
  bound : ∀ k ∈ o, 1 ≤ k ∧ k ≤ n - 1 ∧ (d ≠ 0 → k ≤ d)

/-- `e_i` and `e_j` lie in the same part of the partition with the code `(d, o)`. -/
def Rel (n d : ℕ) (o : Option ℕ) (i j : ℕ) : Prop :=
  (i = n ∧ j = n) ∨ (i ≠ n ∧ j ≠ n ∧ i ≡ j [MOD d]) ∨
    (i ≠ n ∧ j = n ∧ ∃ k ∈ o, i ≡ k [MOD d]) ∨ (i = n ∧ j ≠ n ∧ ∃ k ∈ o, j ≡ k [MOD d])

instance (n d : ℕ) (o : Option ℕ) (i j : ℕ) : Decidable (Rel n d o i j) := by
  unfold Rel
  infer_instance

theorem HasCode.deg_eq_iff {n d : ℕ} {o : Option ℕ} {x y : G} (h : HasCode n x y d o) {i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    deg n x y i = deg n x y j ↔ Rel n d o i j := by
  by_cases h1 : i = n <;> by_cases h2 : j = n
  · simp [Rel, h1, h2]
  · simp only [deg, h1, h2, Rel, ite_true, ite_false, true_and, false_and, and_false, ne_eq,
      not_true, not_false_eq_true, false_or]
    rw [← h.last j hj (by omega), eq_comm]
  · simp only [deg, h1, h2, Rel, ite_true, ite_false, true_and, false_and, and_false, ne_eq,
      not_true, not_false_eq_true, false_or, or_false]
    rw [← h.last i hi (by omega)]
  · simp only [deg, h1, h2, Rel, ite_false, true_and, false_and, ne_eq,
      not_false_eq_true, false_or, or_false]
    exact h.chain i j hi (by omega) hj (by omega)

/-- `kx = jx` for `1 ≤ k, j ≤ n - 1` iff `k ≡ j (mod d)`, where `d` is the order of `x` if it is at
most `n - 2`, and `0` otherwise. -/
theorem exists_chain (n : ℕ) (x : G) : ∃ d ≤ n - 2,
    ∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i • x = j • x ↔ i ≡ j [MOD d]) := by
  by_cases h : addOrderOf x ≤ n - 2
  · exact ⟨addOrderOf x, h, fun i j _ _ _ _ => nsmul_eq_nsmul_iff_modEq⟩
  · refine ⟨0, Nat.zero_le _, fun i j hi hin hj hjn => ?_⟩
    rw [nsmul_eq_nsmul_iff_modEq, Nat.modEq_zero_iff]
    refine ⟨fun hm => ?_, fun hm => hm ▸ rfl⟩
    rcases le_total i j with hij | hij
    · have := fun hp => Nat.le_of_dvd hp ((Nat.modEq_iff_dvd' hij).1 hm)
      by_contra hne
      have := this (by omega)
      omega
    · have := fun hp => Nat.le_of_dvd hp ((Nat.modEq_iff_dvd' hij).1 hm.symm)
      by_contra hne
      have := this (by omega)
      omega

/-- Every natural number is congruent modulo `d ≥ 1` to exactly one of `1, …, d`. -/
theorem exists_rep {d : ℕ} (hd : 1 ≤ d) (a : ℕ) : ∃ k, 1 ≤ k ∧ k ≤ d ∧ k ≡ a [MOD d] := by
  by_cases h : a % d = 0
  · exact ⟨d, hd, le_rfl, by simp [Nat.ModEq, h]⟩
  · exact ⟨a % d, by omega, (Nat.mod_lt _ hd).le, Nat.mod_modEq _ _⟩

theorem rep_unique {d k l : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (hl : 1 ≤ l) (hld : l ≤ d)
    (h : k ≡ l [MOD d]) : k = l := by
  rcases le_total k l with hkl | hkl
  · have := fun hp => Nat.le_of_dvd hp ((Nat.modEq_iff_dvd' hkl).1 h)
    by_contra hne
    have := this (by omega)
    omega
  · have := fun hp => Nat.le_of_dvd hp ((Nat.modEq_iff_dvd' hkl).1 h.symm)
    by_contra hne
    have := this (by omega)
    omega

/-- A code is determined by `d` and, if `y = k x`, by `k`. -/
theorem HasCode.of_some {n d k : ℕ} {x y : G} (hd : d ≤ n - 2)
    (hc : ∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i • x = j • x ↔ i ≡ j [MOD d]))
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hkd : d ≠ 0 → k ≤ d) (hy : k • x = y) :
    HasCode n x y d (some k) := by
  refine ⟨hd, hc, fun i hi hin => ?_, ?_⟩
  · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ← hy]
    exact hc i k hi hin hk hkn
  · rintro l hl
    obtain rfl := Option.some.inj hl
    exact ⟨hk, hkn, hkd⟩

theorem HasCode.of_none {n d : ℕ} {x y : G} (hd : d ≤ n - 2)
    (hc : ∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i • x = j • x ↔ i ≡ j [MOD d]))
    (hy : ∀ i, 1 ≤ i → i ≤ n - 1 → i • x ≠ y) : HasCode n x y d none :=
  ⟨hd, hc, fun i hi hin => by simpa using hy i hi hin, by simp⟩

/-- Every pair of degrees has a code. -/
theorem exists_code (n : ℕ) (x y : G) : ∃ d o, HasCode n x y d o := by
  obtain ⟨d, hd, hc⟩ := exists_chain n x
  by_cases h : ∃ i, 1 ≤ i ∧ i ≤ n - 1 ∧ i • x = y
  · obtain ⟨i, hi, hin, hy⟩ := h
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact ⟨0, some i, .of_some hd hc hi hin (by simp) hy⟩
    · obtain ⟨k, hk, hkd, hki⟩ := exists_rep hd0 i
      exact ⟨d, some k, .of_some hd hc hk (by omega) (fun _ => hkd)
        (by rw [← hy]; exact (hc k i hk (by omega) hi hin).2 hki)⟩
  · push Not at h
    exact ⟨d, none, .of_none hd hc h⟩

/-- The code is recovered from the partition. -/
theorem HasCode.unique {n d d' : ℕ} {o o' : Option ℕ} {x y : G} {x' y' : H}
    (h : HasCode n x y d o) (h' : HasCode n x' y' d' o')
    (hs : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      (deg n x y i = deg n x y j ↔ deg n x' y' i = deg n x' y' j)) : d = d' ∧ o = o' := by
  have hd := h.d_le
  have hd' := h'.d_le
  have hc : ∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i ≡ j [MOD d] ↔ i ≡ j [MOD d']) := by
    intro i j hi hin hj hjn
    have := hs i j hi (by omega) hj (by omega)
    rw [deg_of_lt _ _ (by omega), deg_of_lt _ _ (by omega), deg_of_lt _ _ (by omega),
      deg_of_lt _ _ (by omega), h.chain i j hi hin hj hjn, h'.chain i j hi hin hj hjn] at this
    exact this
  have hl : ∀ i, 1 ≤ i → i ≤ n - 1 → ((∃ k ∈ o, i ≡ k [MOD d]) ↔ ∃ k ∈ o', i ≡ k [MOD d']) := by
    intro i hi hin
    have := hs i n hi (by omega) (by omega) le_rfl
    rw [deg_last, deg_last, deg_of_lt _ _ (by omega), deg_of_lt _ _ (by omega),
      h.last i hi hin, h'.last i hi hin] at this
    exact this
  have key : ∀ a b : ℕ, a ≤ n - 2 → b ≤ n - 2 → a ≠ 0 →
      (∀ i j, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n - 1 → (i ≡ j [MOD a] ↔ i ≡ j [MOD b])) →
      b ∣ a := by
    intro a b ha hb ha0 hab
    have := (hab 1 (1 + a) le_rfl (by omega) (by omega) (by omega)).1
      ((Nat.modEq_iff_dvd' (by omega)).2 (by simp))
    simpa using (Nat.modEq_iff_dvd' (by omega)).1 this
  have hdd : d = d' := by
    by_cases h0 : d = 0 <;> by_cases h0' : d' = 0
    · omega
    · have := key d' d hd' hd h0' fun i j a b c e => (hc i j a b c e).symm
      rw [h0, zero_dvd_iff] at this
      omega
    · have := key d d' hd hd' h0 hc
      rw [h0', zero_dvd_iff] at this
      omega
    · exact Nat.dvd_antisymm (key d' d hd' hd h0' fun i j a b c e => (hc i j a b c e).symm)
        (key d d' hd hd' h0 hc)
  subst hdd
  refine ⟨rfl, ?_⟩
  have huniq : ∀ k l, 1 ≤ k ∧ k ≤ n - 1 ∧ (d ≠ 0 → k ≤ d) → 1 ≤ l ∧ l ≤ n - 1 ∧ (d ≠ 0 → l ≤ d) →
      k ≡ l [MOD d] → k = l := by
    intro k l hk hl hkl
    by_cases h0 : d = 0
    · subst h0
      exact Nat.modEq_zero_iff.1 hkl
    · exact rep_unique hk.1 (hk.2.2 h0) hl.1 (hl.2.2 h0) hkl
  rcases o with _ | k <;> rcases o' with _ | k'
  · rfl
  · have hk := h'.bound k' rfl
    obtain ⟨l, hl, -⟩ := (hl k' hk.1 hk.2.1).2 ⟨k', rfl, rfl⟩
    cases hl
  · have hk := h.bound k rfl
    obtain ⟨l, hl, -⟩ := (hl k hk.1 hk.2.1).1 ⟨k, rfl, rfl⟩
    cases hl
  · have hk := h.bound k rfl
    obtain ⟨l, hl', hkl⟩ := (hl k hk.1 hk.2.1).1 ⟨k, rfl, rfl⟩
    rw [huniq k l hk (h'.bound l hl') hkl]
    exact hl'.symm

/-! ### The degrees in `ℤ_d` -/

theorem natCast_chain (d i j : ℕ) : i • (1 : ZMod d) = j • (1 : ZMod d) ↔ i ≡ j [MOD d] := by
  rw [nsmul_one, nsmul_one, ZMod.natCast_eq_natCast_iff]

/-- The degrees `deg e_i = ī`, `deg e_n = k̄` in `ℤ_d`. -/
theorem hasCode_zmod {n d k : ℕ} (hd : d ≤ n - 2) (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (hkd : d ≠ 0 → k ≤ d) : HasCode n (1 : ZMod d) (k : ZMod d) d (some k) :=
  .of_some hd (fun i j _ _ _ _ => natCast_chain d i j) hk hkn hkd (nsmul_one k)

/-! ### The residue classes (g:eq:classes) -/

/-- The number `m_r` (g:eq:classes): for `N = m d + p`, `0 ≤ p ≤ d - 1`, it is `m` if `r ≤ p` and
`m - 1` if `r > p`. -/
def classLen (N d r : ℕ) : ℕ := if r ≤ N % d then N / d else N / d - 1

/-- The indices `r, r + d, …, r + m_r d`. For `d = 0` and `r ≤ N` this is `{r}`. -/
def resClass (N d r : ℕ) : Set ℕ := (fun t => r + t * d) '' Set.Iic (classLen N d r)

/-- `m_r` is the largest integer with `r + m_r d ≤ N`. -/
theorem le_classLen_iff {N d r t : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d) (hdN : d ≤ N) :
    t ≤ classLen N d r ↔ r + t * d ≤ N := by
  have h1 := Nat.div_add_mod N d
  have h2 := Nat.mod_lt N (by omega : d > 0)
  have hq : 1 ≤ N / d := Nat.div_pos (by omega) (by omega)
  rw [mul_comm] at h1
  unfold classLen
  split_ifs with hrp
  · constructor
    · intro ht
      have := Nat.mul_le_mul_right d ht
      omega
    · intro h
      by_contra ht
      have := Nat.mul_le_mul_right d (show N / d + 1 ≤ t by omega)
      rw [add_one_mul] at this
      omega
  · constructor
    · intro ht
      have := Nat.mul_le_mul_right d ht
      rw [Nat.sub_one_mul] at this
      have : d ≤ N / d * d := Nat.le_mul_of_pos_left d (by omega)
      omega
    · intro h
      by_contra ht
      have := Nat.mul_le_mul_right d (show N / d ≤ t by omega)
      omega

theorem mem_resClass {N d r k : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) (hrd : d ≠ 0 → r ≤ d)
    (hdN : d ≤ N) : k ∈ resClass N d r ↔ 1 ≤ k ∧ k ≤ N ∧ k ≡ r [MOD d] := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [resClass, classLen, Nat.mod_zero, hrN, ite_true, Nat.div_zero, Set.mem_image,
      Set.mem_Iic, mul_zero, add_zero, Nat.modEq_zero_iff]
    constructor
    · rintro ⟨_, _, rfl⟩
      exact ⟨hr, hrN, rfl⟩
    · rintro ⟨_, _, rfl⟩
      exact ⟨0, le_rfl, rfl⟩
  · have hrd := hrd (by omega)
    simp only [resClass, Set.mem_image, Set.mem_Iic, le_classLen_iff hd hr hrd hdN]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by omega, ht, by simp [Nat.ModEq]⟩
    · rintro ⟨hk, hkN, hkr⟩
      have hrk : r ≤ k := by
        by_contra hlt
        have := rep_unique hk (by omega) hr hrd hkr
        omega
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hrk).1 hkr.symm
      rw [mul_comm] at hc
      exact ⟨c, by omega, by omega⟩

/-! ### The congruence `2k ≡ M (mod d)` -/

/-- For odd `d` there is exactly one `k ∈ {1, …, d}` with `2k ≡ M (mod d)`. -/
theorem card_odd {d : ℕ} (hd : Odd d) (M : ℕ) :
    Nat.card {k : Fin d // 2 * ((k : ℕ) + 1) ≡ M [MOD d]} = 1 := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨k, hk, hkd, hkM⟩ := exists_rep (d := 2 * c + 1) (by omega) (M * (c + 1))
  have h2 : 2 * k ≡ M [MOD 2 * c + 1] := by
    refine (hkM.mul_left 2).trans ?_
    rw [show 2 * (M * (c + 1)) = M + (2 * c + 1) * M by ring]
    simp [Nat.ModEq]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟨k - 1, by omega⟩, by simpa [Nat.sub_add_cancel hk] using h2⟩⟩
  have hab := a.property.trans b.property.symm
  have hcop : Nat.gcd (2 * c + 1) 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod]
  have := rep_unique (by omega) (by omega) (by omega) (by omega)
    (Nat.ModEq.cancel_left_of_coprime hcop hab)
  exact Subtype.ext (Fin.ext (by omega))

/-- For even `d` and `M = 2q` the solutions of `2k ≡ M (mod d)` are `k ≡ q` and
`k ≡ q + d/2 (mod d)`. -/
theorem two_mul_modEq_iff {c k q : ℕ} :
    2 * k ≡ 2 * q [MOD 2 * c] ↔ k ≡ q [MOD 2 * c] ∨ k ≡ q + c [MOD 2 * c] := by
  rw [Nat.ModEq.mul_left_cancel_iff' two_ne_zero]
  constructor
  · intro h
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at h
    rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := h
    obtain ⟨s, rfl | rfl⟩ := Int.even_or_odd' t
    · left; exact ⟨s, by push_cast; linarith⟩
    · right; exact ⟨s + 1, by push_cast; linarith⟩
  · rintro (h | h)
    · exact h.of_dvd (by simp)
    · exact (h.of_dvd (by simp)).trans (by simp [Nat.ModEq])

/-- For even `d` and even `M` there are exactly two `k ∈ {1, …, d}` with `2k ≡ M (mod d)`. -/
theorem card_even_even {d : ℕ} (hd0 : 1 ≤ d) (hd : Even d) {M : ℕ} (hM : Even M) :
    Nat.card {k : Fin d // 2 * ((k : ℕ) + 1) ≡ M [MOD d]} = 2 := by
  obtain ⟨c, rfl⟩ := even_iff_exists_two_mul.1 hd
  obtain ⟨q, rfl⟩ := even_iff_exists_two_mul.1 hM
  obtain ⟨k, hk, hkd, hkM⟩ := exists_rep hd0 q
  obtain ⟨l, hl, hld, hlM⟩ := exists_rep hd0 (q + c)
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨⟨k - 1, by omega⟩, ?_⟩, ⟨⟨l - 1, by omega⟩, ?_⟩, ?_, ?_⟩
  · simp only [Nat.sub_add_cancel hk]
    exact two_mul_modEq_iff.2 (Or.inl hkM)
  · simp only [Nat.sub_add_cancel hl]
    exact two_mul_modEq_iff.2 (Or.inr hlM)
  · intro h
    have hkl : k = l := by
      have := congrArg (fun z : {k : Fin (2 * c) // _} => ((z : Fin (2 * c)) : ℕ)) h
      simp only at this
      omega
    subst hkl
    have := (hkM.symm.trans hlM)
    have := (Nat.modEq_iff_dvd' (by omega)).1 this
    rw [Nat.add_sub_cancel_left] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases two_mul_modEq_iff.1 z.property with h | h
    · left
      have := rep_unique (by omega) (by omega) hk hkd (h.trans hkM.symm)
      exact Subtype.ext (Fin.ext (by simp only; omega))
    · right
      have := rep_unique (by omega) (by omega) hl hld (h.trans hlM.symm)
      exact Subtype.ext (Fin.ext (by simp only; omega))

/-- For even `d` and odd `M` there is no `k` with `2k ≡ M (mod d)`. -/
theorem not_modEq_of_even {d M k : ℕ} (hd : Even d) (hM : Odd M) : ¬ 2 * k ≡ M [MOD d] := by
  intro h
  have := h.of_dvd (even_iff_two_dvd.1 hd)
  unfold Nat.ModEq at this
  obtain ⟨q, rfl⟩ := hM
  omega

theorem card_even_odd {d : ℕ} (hd : Even d) {M : ℕ} (hM : Odd M) :
    Nat.card {k : Fin d // 2 * ((k : ℕ) + 1) ≡ M [MOD d]} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun z => not_modEq_of_even hd hM z.property⟩

/-- The number of pairs `(d, k)`, `1 ≤ d ≤ 2q`, `1 ≤ k ≤ d`, `2k ≡ M (mod d)`, for odd `M`. -/
theorem sum_card_odd {M : ℕ} (hM : Odd M) (q : ℕ) :
    ∑ d ∈ Finset.range (2 * q), Nat.card {k : Fin (d + 1) // 2 * ((k : ℕ) + 1) ≡ M [MOD d + 1]} =
      q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      card_odd ⟨q, rfl⟩, card_even_odd ⟨q + 1, by ring⟩ hM]

/-- The number of pairs `(d, k)`, `1 ≤ d ≤ 2q + 1`, `1 ≤ k ≤ d`, `2k ≡ M (mod d)`, for even `M`. -/
theorem sum_card_even {M : ℕ} (hM : Even M) (q : ℕ) :
    ∑ d ∈ Finset.range (2 * q + 1),
      Nat.card {k : Fin (d + 1) // 2 * ((k : ℕ) + 1) ≡ M [MOD d + 1]} = 3 * q + 1 := by
  induction q with
  | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
            exact card_odd ⟨0, rfl⟩ M
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, card_even_even (by omega) ⟨q + 1, by ring⟩ hM,
      card_odd ⟨q + 1, by ring⟩]
    ring

end BasisPartition

end ZinbielGradings
