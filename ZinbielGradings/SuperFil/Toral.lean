import ZinbielGradings.Filiform.F1
import ZinbielGradings.SuperFil.Gradings

/-!
# Maximal tori and toral gradings of the filiform Zinbiel superalgebras (Section 5.8)

The groups `D` of diagonal automorphisms in the cases (A)–(G) (the table of Section 5.6), the
maximal tori `T` and the toral gradings: Theorem (gs:thm:toral). -/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace SFil

open BasisPartition

/-! ### The groups of pairs `(a, b)` -/

namespace Case

theorem rel_zero (n : ℕ) (c : Case) {X : Type*} [AddCommGroup X] : c.Rel n (0 : X) 0 := by
  cases c <;> simp [Rel]

theorem rel_add {n : ℕ} {c : Case} {X : Type*} [AddCommGroup X] {x y x' y' : X}
    (h : c.Rel n x y) (h' : c.Rel n x' y') : c.Rel n (x + x') (y + y') := by
  have key : ∀ {t s : ℕ} {a b a' b' : X}, t • b = s • a → t • b' = s • a' →
      t • (b + b') = s • (a + a') := fun h h' => by rw [smul_add, smul_add, h, h']
  have key1 : ∀ {s : ℕ} {a b a' b' : X}, b = s • a → b' = s • a' → b + b' = s • (a + a') :=
    fun h h' => by rw [smul_add, h, h']
  cases c with
  | A => trivial
  | B => exact key1 h h'
  | C => exact key1 h h'
  | D => exact key h h'
  | E => exact key h h'
  | F => exact ⟨key1 h.1 h'.1, key h.2 h'.2⟩
  | G => exact ⟨key1 h.1 h'.1, key h.2 h'.2⟩

theorem rel_neg {n : ℕ} {c : Case} {X : Type*} [AddCommGroup X] {x y : X}
    (h : c.Rel n x y) : c.Rel n (-x) (-y) := by
  have key : ∀ {t s : ℕ} {a b : X}, t • b = s • a → t • -b = s • -a := fun h => by
    rw [smul_neg, smul_neg, h]
  have key1 : ∀ {s : ℕ} {a b : X}, b = s • a → -b = s • -a := fun h => by rw [smul_neg, h]
  cases c with
  | A => trivial
  | B => exact key1 h
  | C => exact key1 h
  | D => exact key h
  | E => exact key h
  | F => exact ⟨key1 h.1, key h.2⟩
  | G => exact ⟨key1 h.1, key h.2⟩

/-- The group of the pairs `(a, b)` satisfying the condition of the table of diagonal automorphisms
in Section 5.6, that is, the relations (gs:eq:rel) in the multiplicative form. -/
def relSub (K : Type*) [Field K] (n : ℕ) (c : Case) : Subgroup (Kˣ × Kˣ) where
  carrier := {p | c.Rel n (Additive.ofMul p.1) (Additive.ofMul p.2)}
  mul_mem' h h' := rel_add h h'
  one_mem' := rel_zero n c
  inv_mem' h := rel_neg h

/-- The group `{(a^u, a^v) | a ∈ Kˣ}`. -/
def curve (K : Type*) [Field K] (u v : ℕ) : Subgroup (Kˣ × Kˣ) :=
  ((powMonoidHom u).prod (powMonoidHom v)).range

theorem mem_curve {K : Type*} [Field K] {u v : ℕ} {p : Kˣ × Kˣ} :
    p ∈ curve K u v ↔ ∃ a : Kˣ, p = (a ^ u, a ^ v) :=
  ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

/-- The pairs `(a, b)` with `t_{a,b} ∈ T`, where `T` is the torus of (gs:thm:toral): `T = {t_{a,b}}`
in the case (A), `{t_{a,a^{n-2}}}` in (B), `{t_{a,a^{n-3}}}` in (C), `{t_{c²,c^{n-1}}}` in (D) for
even `n`, `{t_{a,a^{N/2}}}` in (D) for odd `n`, `{t_{a,a^{(N-1)/2}}}` in (E), and `1` in (F), (G).
-/
def torusSub (K : Type*) [Field K] (n : ℕ) : Case → Subgroup (Kˣ × Kˣ)
  | A => ⊤
  | B => curve K 1 (n - 2)
  | C => curve K 1 (n - 3)
  | D => if Even n then curve K 2 (n - 1) else curve K 1 ((n - 1) / 2)
  | E => curve K 1 ((n - 2) / 2)
  | F => ⊥
  | G => ⊥

section Groups

variable {K : Type*} [Field K] {n : ℕ}

theorem mem_relSub {c : Case} {p : Kˣ × Kˣ} :
    p ∈ relSub K n c ↔ c.Rel n (Additive.ofMul p.1) (Additive.ofMul p.2) := Iff.rfl

/-- The table of Section 5.6, the case (A): no conditions. -/
theorem mem_relSub_A {p : Kˣ × Kˣ} : p ∈ relSub K n A := trivial

/-- The table of Section 5.6, `A^n_1`, `C^n_{1,0}`: `b = a^{n-2}`. -/
theorem mem_relSub_B {p : Kˣ × Kˣ} : p ∈ relSub K n B ↔ p.2 = p.1 ^ (n - 2) := Iff.rfl

/-- The table of Section 5.6, `B^n_{1,0}`, `D^n_{1,0}`, `B^5_{1,α}`: `b = a^{n-3}`. -/
theorem mem_relSub_C {p : Kˣ × Kˣ} : p ∈ relSub K n C ↔ p.2 = p.1 ^ (n - 3) := Iff.rfl

/-- The table of Section 5.6, `E^n_1`, `B^n_{0,1}`, `C^n_{0,1}`: `b² = a^{n-1}`. -/
theorem mem_relSub_D {p : Kˣ × Kˣ} : p ∈ relSub K n D ↔ p.2 ^ 2 = p.1 ^ (n - 1) := Iff.rfl

/-- The table of Section 5.6, `D^n_{0,1}`: `b² = a^{n-2}`. -/
theorem mem_relSub_E {p : Kˣ × Kˣ} : p ∈ relSub K n E ↔ p.2 ^ 2 = p.1 ^ (n - 2) := Iff.rfl

/-- The table of Section 5.6, `B^n_{1,1}`, `n ≥ 7`: `b = a^{n-3}`, `a^{n-5} = 1`. -/
theorem mem_relSub_F (hn : 5 ≤ n) {p : Kˣ × Kˣ} :
    p ∈ relSub K n F ↔ p.2 = p.1 ^ (n - 3) ∧ p.1 ^ (n - 5) = 1 := by
  refine and_congr_right fun h => ?_
  have h : p.2 = p.1 ^ (n - 3) := h
  change p.2 ^ 2 = p.1 ^ (n - 1) ↔ _
  rw [h, ← pow_mul, show (n - 3) * 2 = n - 5 + (n - 1) by omega, pow_add, mul_eq_right]

/-- The table of Section 5.6, `C^n_{1,1}`: `b = a^{n-2}`, `a^{n-3} = 1`. -/
theorem mem_relSub_G (hn : 5 ≤ n) {p : Kˣ × Kˣ} :
    p ∈ relSub K n G ↔ p.2 = p.1 ^ (n - 2) ∧ p.1 ^ (n - 3) = 1 := by
  refine and_congr_right fun h => ?_
  have h : p.2 = p.1 ^ (n - 2) := h
  change p.2 ^ 2 = p.1 ^ (n - 1) ↔ _
  rw [h, ← pow_mul, show (n - 2) * 2 = n - 3 + (n - 1) by omega, pow_add, mul_eq_right]

theorem relSub_D_even (hn : 5 ≤ n) (he : Even n) : relSub K n D = curve K 2 (n - 1) := by
  ext ⟨a, b⟩
  rw [mem_relSub_D, mem_curve]
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := by
      rw [Nat.even_iff] at he
      exact ⟨(n - 2) / 2, by omega⟩
    change b ^ 2 = a ^ (2 * m + 1) at h
    have hc : (b * (a ^ m)⁻¹) ^ 2 = a := by
      rw [mul_pow, h, inv_pow, ← pow_mul, mul_comm m 2, pow_succ, mul_right_comm, mul_inv_cancel,
        one_mul]
    refine ⟨b * (a ^ m)⁻¹, Prod.ext hc.symm ?_⟩
    change b = (b * (a ^ m)⁻¹) ^ (2 * m + 1)
    rw [pow_succ, pow_mul, hc, mul_comm b, mul_inv_cancel_left]
  · rintro ⟨c, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change (c ^ (n - 1)) ^ 2 = (c ^ 2) ^ (n - 1)
    rw [← pow_mul, ← pow_mul, mul_comm]

/-- If `b² = a^{2m}`, then `b = ± a^m`. -/
theorem sq_iff {m : ℕ} {a b : Kˣ} : b ^ 2 = a ^ (2 * m) ↔ b = a ^ m ∨ b = -a ^ m := by
  rw [mul_comm 2 m, pow_mul]
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- The table of Section 5.6, `E^n_1`, `B^n_{0,1}`, `C^n_{0,1}` for odd `n`:
`D = {t_{a, ± a^{(n-1)/2}}}`. -/
theorem mem_relSub_D_odd (ho : Odd n) {p : Kˣ × Kˣ} :
    p ∈ relSub K n D ↔ p.2 = p.1 ^ ((n - 1) / 2) ∨ p.2 = -p.1 ^ ((n - 1) / 2) := by
  rw [Nat.odd_iff] at ho
  rw [mem_relSub_D, ← sq_iff, show 2 * ((n - 1) / 2) = n - 1 by omega]

/-- The table of Section 5.6, `D^n_{0,1}`: `D = {t_{a, ± a^{(n-2)/2}}}`. -/
theorem mem_relSub_E' (he : Even n) {p : Kˣ × Kˣ} :
    p ∈ relSub K n E ↔ p.2 = p.1 ^ ((n - 2) / 2) ∨ p.2 = -p.1 ^ ((n - 2) / 2) := by
  rw [Nat.even_iff] at he
  rw [mem_relSub_E, ← sq_iff, show 2 * ((n - 2) / 2) = n - 2 by omega]

theorem mem_curve_one {m : ℕ} {p : Kˣ × Kˣ} : p ∈ curve K 1 m ↔ p.2 = p.1 ^ m := by
  rw [mem_curve]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨p.1, Prod.ext (pow_one _).symm h⟩

theorem torusSub_D_even (he : Even n) : torusSub K n D = curve K 2 (n - 1) := ite_eq_left he

theorem torusSub_D_odd (ho : Odd n) : torusSub K n D = curve K 1 ((n - 1) / 2) :=
  ite_eq_right (Nat.not_even_iff_odd.2 ho)

/-- `T = D` in the cases (A), (B), (C) and in the case (D) for even `n`. -/
theorem torusSub_eq (hn : 5 ≤ n) {c : Case} (hc : c = A ∨ c = B ∨ c = C ∨ c = D ∧ Even n) :
    torusSub K n c = relSub K n c := by
  rcases hc with rfl | rfl | rfl | ⟨rfl, he⟩
  · ext p; exact iff_of_true trivial trivial
  · ext p; exact mem_curve_one
  · ext p; exact mem_curve_one
  · rw [torusSub_D_even he, relSub_D_even hn he]

theorem torusSub_le (hn : 5 ≤ n) {c : Case} (hc : c.Bound n) : torusSub K n c ≤ relSub K n c := by
  cases c with
  | D =>
    rcases Nat.even_or_odd n with he | ho
    · exact (torusSub_eq hn (Or.inr (Or.inr (Or.inr ⟨rfl, he⟩)))).le
    · intro p hp
      rw [torusSub_D_odd ho, mem_curve_one] at hp
      exact (mem_relSub_D_odd ho).2 (Or.inl hp)
  | E => exact fun p hp => (mem_relSub_E' hc).2 (Or.inl (mem_curve_one.1 hp))
  | F => exact bot_le
  | G => exact bot_le
  | A => exact (torusSub_eq hn (Or.inl rfl)).le
  | B => exact (torusSub_eq hn (Or.inr (Or.inl rfl))).le
  | C => exact (torusSub_eq hn (Or.inr (Or.inr (Or.inl rfl)))).le

theorem relIndex_half [CharZero K] {m : ℕ} {R : Subgroup (Kˣ × Kˣ)}
    (hR : ∀ p, p ∈ R ↔ p.2 = p.1 ^ m ∨ p.2 = -p.1 ^ m) : (curve K 1 m).relIndex R = 2 := by
  rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  refine ⟨(1, -1), (hR _).2 (Or.inr (by simp)), fun h => ?_, fun p hp => ?_⟩
  · have := mem_curve_one.1 h
    simp only [one_pow, Units.ext_iff, Units.val_neg, Units.val_one] at this
    norm_num at this
  · rw [mem_curve_one, mem_curve_one]
    rcases (hR p).1 hp with h | h
    · exact Or.inr h
    · left
      simp [h]

/-- In the case (D) for odd `n` the torus `T` has index `2` in `D`. -/
theorem relIndex_D_odd [CharZero K] (ho : Odd n) :
    (torusSub K n D).relIndex (relSub K n D) = 2 := by
  rw [torusSub_D_odd ho]
  exact relIndex_half fun _ => mem_relSub_D_odd ho

/-- In the case (E) the torus `T` has index `2` in `D`. -/
theorem relIndex_E [CharZero K] (he : Even n) :
    (torusSub K n E).relIndex (relSub K n E) = 2 :=
  relIndex_half fun _ => mem_relSub_E' he

theorem equiv_half [CharZero K] {m : ℕ} {R : Subgroup (Kˣ × Kˣ)}
    (hR : ∀ p, p ∈ R ↔ p.2 ^ 2 = p.1 ^ (2 * m)) :
    Nonempty (R ≃* Kˣ × Multiplicative (ZMod 2)) := by
  have e : R ≃* Kˣ × rootsOfUnity 2 K :=
    { toFun := fun p => (p.1.1, ⟨p.1.2 * (p.1.1 ^ m)⁻¹, (mem_rootsOfUnity _ _).2 (by
        rw [mul_pow, (hR _).1 p.2, inv_pow, ← pow_mul, mul_comm m 2, mul_inv_cancel])⟩)
      invFun := fun q => ⟨(q.1, q.2.1 * q.1 ^ m), (hR _).2 (by
        change (q.2.1 * q.1 ^ m) ^ 2 = q.1 ^ (2 * m)
        rw [mul_pow, (mem_rootsOfUnity _ _).1 q.2.2, one_mul, ← pow_mul, mul_comm m 2])⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (inv_mul_cancel_right _ _))
      right_inv := fun q => Prod.ext rfl (Subtype.ext (mul_inv_cancel_right _ _))
      map_mul' := fun p q => Prod.ext rfl (Subtype.ext (by
        change p.1.2 * q.1.2 * ((p.1.1 * q.1.1) ^ m)⁻¹ =
          p.1.2 * (p.1.1 ^ m)⁻¹ * (q.1.2 * (q.1.1 ^ m)⁻¹)
        rw [mul_pow, mul_inv, mul_mul_mul_comm])) }
  have hcard : Nat.card (rootsOfUnity 2 K) = 2 :=
    (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm : IsPrimitiveRoot (-1 : K) 2).card_rootsOfUnity
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨e.trans ((MulEquiv.refl _).prodCongr
    (mulEquivOfPrimeCardEq (p := 2) hcard (by simp)))⟩

/-- The table of Section 5.6, `E^n_1`, `B^n_{0,1}`, `C^n_{0,1}` for odd `n`: `D ≅ K^* × ℤ_2`. -/
theorem relSub_D_odd_equiv [CharZero K] (ho : Odd n) :
    Nonempty (relSub K n D ≃* Kˣ × Multiplicative (ZMod 2)) := by
  rw [Nat.odd_iff] at ho
  exact equiv_half (m := (n - 1) / 2) fun p => by
    rw [mem_relSub_D, show 2 * ((n - 1) / 2) = n - 1 by omega]

/-- The table of Section 5.6, `D^n_{0,1}`: `D ≅ K^* × ℤ_2`. -/
theorem relSub_E_equiv [CharZero K] (he : Even n) :
    Nonempty (relSub K n E ≃* Kˣ × Multiplicative (ZMod 2)) := by
  rw [Nat.even_iff] at he
  exact equiv_half (m := (n - 2) / 2) fun p => by
    rw [mem_relSub_E, show 2 * ((n - 2) / 2) = n - 2 by omega]

/-- The group `{(a, a^s) | a^t = 1}` is isomorphic to the group of `t`-th roots of unity. -/
theorem nonempty_equiv_rootsOfUnity {s t : ℕ} {R : Subgroup (Kˣ × Kˣ)}
    (hR : ∀ p, p ∈ R ↔ p.2 = p.1 ^ s ∧ p.1 ^ t = 1) : Nonempty (R ≃* rootsOfUnity t K) :=
  ⟨{ toFun := fun p => ⟨p.1.1, (mem_rootsOfUnity _ _).2 ((hR _).1 p.2).2⟩
     invFun := fun a => ⟨(a.1, a.1 ^ s), (hR _).2 ⟨rfl, (mem_rootsOfUnity _ _).1 a.2⟩⟩
     left_inv := fun p => Subtype.ext (Prod.ext rfl ((hR _).1 p.2).1.symm)
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }⟩

theorem cyclic_of_equiv [CharZero K] [IsAlgClosed K] {t : ℕ} (ht : 1 ≤ t)
    {R : Subgroup (Kˣ × Kˣ)} (h : Nonempty (R ≃* rootsOfUnity t K)) :
    IsCyclic R ∧ Nat.card R = t := by
  obtain ⟨e⟩ := h
  have : NeZero t := ⟨by omega⟩
  have : NeZero (t : K) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K t
  simpa using hζ.card_rootsOfUnity

/-- The table of Section 5.6, `B^n_{1,1}`: `D ≅ ℤ_{n-5}`. -/
theorem relSub_F_cyclic [CharZero K] [IsAlgClosed K] (hn : 7 ≤ n) :
    IsCyclic (relSub K n F) ∧ Nat.card (relSub K n F) = n - 5 :=
  cyclic_of_equiv (by omega) (nonempty_equiv_rootsOfUnity fun _ => mem_relSub_F (by omega))

/-- The table of Section 5.6, `C^n_{1,1}`: `D ≅ ℤ_{n-3}`. -/
theorem relSub_G_cyclic [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n) :
    IsCyclic (relSub K n G) ∧ Nat.card (relSub K n G) = n - 3 :=
  cyclic_of_equiv (by omega) (nonempty_equiv_rootsOfUnity fun _ => mem_relSub_G (by omega))

theorem nonempty_curve_equiv {u v : ℕ} (h : Nat.Coprime u v) : Nonempty (curve K u v ≃* Kˣ) := by
  have hinj : Function.Injective ((powMonoidHom u).prod (powMonoidHom v) : Kˣ →* Kˣ × Kˣ) := by
    refine (injective_iff_map_eq_one _).2 fun a ha => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    rw [Nat.Coprime.gcd_eq_one h, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact this
  exact ⟨(MonoidHom.ofInjective hinj).symm⟩

/-- `T ≅ (K^*)²` in the case (A). -/
theorem torusSub_A_equiv : Nonempty (torusSub K n A ≃* Kˣ × Kˣ) := ⟨Subgroup.topEquiv⟩

/-- `T ≅ K^*` in the cases (B), (C), (D), (E). -/
theorem torusSub_equiv (hn : 5 ≤ n) {c : Case} (hc : c = B ∨ c = C ∨ c = D ∨ c = E) :
    Nonempty (torusSub K n c ≃* Kˣ) := by
  rcases hc with rfl | rfl | rfl | rfl
  · exact nonempty_curve_equiv (Nat.coprime_one_left _)
  · exact nonempty_curve_equiv (Nat.coprime_one_left _)
  · rcases Nat.even_or_odd n with he | ho
    · rw [torusSub_D_even he]
      refine nonempty_curve_equiv (Nat.coprime_two_left.2 ?_)
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega
    · rw [torusSub_D_odd ho]
      exact nonempty_curve_equiv (Nat.coprime_one_left _)
  · exact nonempty_curve_equiv (Nat.coprime_one_left _)

end Groups

/-! ### The relations in a free abelian group -/

section Free

variable {n : ℕ} {X : Type*} [AddCommGroup X] [HasUniqueDiv X] {x y : X}

theorem half_free {m t : ℕ} (hm : 2 * m = t) (h : 2 • y = t • x) : y = m • x := by
  refine nsmul_right_injective two_ne_zero ?_
  change 2 • y = 2 • m • x
  rw [h, ← hm, mul_nsmul']

/-- In a free abelian group the relations of the case (D) for odd `n` give `y = (N/2) x`. -/
theorem rel_D_free (ho : Odd n) (h : D.Rel n x y) : y = ((n - 1) / 2) • x := by
  rw [Nat.odd_iff] at ho
  exact half_free (by omega) h

/-- In a free abelian group the relation of the case (E) gives `y = ((N-1)/2) x`. -/
theorem rel_E_free (he : Even n) (h : E.Rel n x y) : y = ((n - 2) / 2) • x := by
  rw [Nat.even_iff] at he
  exact half_free (by omega) h

theorem zero_of_nsmul {t : ℕ} (ht : 1 ≤ t) (h : t • x = 0) : x = 0 :=
  nsmul_right_injective (by omega : t ≠ 0) (h.trans (smul_zero t).symm)

/-- In a free abelian group the relations of the cases (F), (G) give `x = y = 0`. -/
theorem rel_FG_free (hn : 5 ≤ n) {c : Case} (hb : c.Bound n) (hc : c = F ∨ c = G)
    (h : c.Rel n x y) : x = 0 ∧ y = 0 := by
  rcases hc with rfl | rfl
  · have hn7 : 7 ≤ n := hb
    obtain ⟨h1, h2⟩ := h
    have h0 : (n - 5) • x = 0 := by
      rw [h1, ← mul_nsmul', show 2 * (n - 3) = n - 5 + (n - 1) by omega, add_nsmul] at h2
      exact add_eq_right.1 h2
    have hx := zero_of_nsmul (by omega) h0
    exact ⟨hx, by rw [h1, hx, smul_zero]⟩
  · obtain ⟨h1, h2⟩ := h
    have h0 : (n - 3) • x = 0 := by
      rw [h1, ← mul_nsmul', show 2 * (n - 2) = n - 3 + (n - 1) by omega, add_nsmul] at h2
      exact add_eq_right.1 h2
    have hx := zero_of_nsmul (by omega) h0
    exact ⟨hx, by rw [h1, hx, smul_zero]⟩

end Free

end Case

/-! ### The groups `D` and `T` -/

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {r : FilName K} {c : Case}

/-- The torus `T` of (gs:thm:toral) for the superalgebra `r` in the case `c`. -/
def torus (r : FilName K) (n : ℕ) (c : Case) : Subgroup ((r.table n).Alg ≃ₐ[K] (r.table n).Alg) :=
  diagSub (r.table n) (Case.torusSub K n c)

/-- The table of diagonal automorphisms in Section 5.6: `D` consists of the automorphisms `t_{a,b}`,
where `(a, b)` satisfies the condition of the case `c` (see `Case.mem_relSub_A`, …,
`Case.mem_relSub_G`). -/
theorem D_eq (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n) :
    D (r.table n) = diagSub (r.table n) (c.relSub K n) := by
  ext φ
  rw [mem_D_iff hn hr, mem_diagSub_iff]
  refine and_congr_right fun _ => ⟨fun ⟨a, b, h1, h2⟩ => ⟨(a, b), ?_, h2⟩,
    fun ⟨p, h1, h2⟩ => ⟨p.1, p.2, ?_, h2⟩⟩
  · exact (Case.relXY_iff hc _ _).1 h1
  · exact (Case.relXY_iff hc _ _).2 h1

/-- For every `(a, b)` satisfying the condition of the case, `t_{a,b}` is an automorphism. -/
theorem exists_t (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n) {p : Kˣ × Kˣ}
    (hp : p ∈ c.relSub K n) : ∃ φ ∈ superAut (r.table n).parity, IsDiag φ (p.1 : K) (p.2 : K) :=
  exists_isDiag hn hr ((Case.relXY_iff hc _ _).2 hp)

/-- The group `{t_{a,b} | (a, b) ∈ R}` is isomorphic to `R`. -/
theorem diagSub_equiv (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {R : Subgroup (Kˣ × Kˣ)} (hR : R ≤ c.relSub K n) :
    Nonempty (R ≃* diagSub (r.table n) R) := by
  choose t ht1 ht2 using fun p : R => exists_t hn hr hc (hR p.2)
  have key : ∀ {φ ψ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg} {a b : K}, IsDiag φ a b →
      IsDiag ψ a b → φ = ψ := by
    intro φ ψ a b h h'
    refine AlgEquiv.toLinearMap_injective (Table.hom_ext fun k hk hkn => ?_)
    exact (h.apply_vec hk hkn).trans (h'.apply_vec hk hkn).symm
  let f : R →* diagSub (r.table n) R :=
    { toFun := fun p => ⟨t p, ht1 p, p.1, p.2, ht2 p⟩
      map_one' := Subtype.ext (key (ht2 1) ⟨fun k _ _ => by simp, by simp⟩)
      map_mul' := fun p q => Subtype.ext (key (ht2 (p * q)) (by
        simpa using (ht2 p).mul (ht2 q))) }
  refine ⟨MulEquiv.ofBijective f ⟨fun p q h => ?_, ?_⟩⟩
  · have h1 : t p = t q := congrArg Subtype.val h
    have h2 := (ht2 p).unique (by omega) (h1 ▸ ht2 q)
    exact Subtype.ext (Prod.ext (Units.ext h2.1) (Units.ext h2.2))
  · rintro ⟨φ, h1, p, hp, h2⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (key (ht2 ⟨p, hp⟩) h2)⟩

theorem torus_le_D (_hn : 5 ≤ n) : torus r n c ≤ D (r.table n) := diagSub_le_D _

/-- Theorem (gs:thm:toral): `T = D` in the cases (A), (B), (C) and in the case (D) for even `n`. -/
theorem torus_eq_D (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    (h : c = .A ∨ c = .B ∨ c = .C ∨ c = .D ∧ Even n) : torus r n c = D (r.table n) := by
  rw [D_eq hn hr hc, torus, Case.torusSub_eq hn h]

/-- The group `{t_{a,b} | (a, b) ∈ R}` is a torus if `R` is the image of `(Kˣ)^ρ` under a pair of
characters. -/
theorem isTorus_diagSub (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {R : Subgroup (Kˣ × Kˣ)} {ρ : ℕ} (χ χ' : Fin ρ → ℤ)
    (hR : ∀ p, p ∈ R ↔ ∃ z : Fin ρ → Kˣ, p = (∏ j, z j ^ χ j, ∏ j, z j ^ χ' j))
    (hrel : R ≤ c.relSub K n) : IsTorus (r.table n).parity (diagSub (r.table n) R) := by
  have key : ∀ (z : Fin ρ → Kˣ) (φ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg),
      IsDiag φ ((∏ j, z j ^ χ j : Kˣ) : K) ((∏ j, z j ^ χ' j : Kˣ) : K) → ∀ i : Fin n,
      φ ((r.table n).e i) = ((∏ j, z j ^
        (if (i : ℕ) + 1 = n then χ' j else (((i : ℕ) + 1 : ℕ) : ℤ) * χ j) : Kˣ) : K) •
          (r.table n).e i := by
    intro z φ hφ i
    rw [← (r.table n).vec_succ, hφ.apply_vec (by omega) (by omega), Fil.eig]
    split_ifs with hi
    · rfl
    · rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
      refine congrArg (fun u : Kˣ => (u : K) • (r.table n).vec ((i : ℕ) + 1))
        (Finset.prod_congr rfl fun j _ => ?_)
      rw [mul_comm ((((i : ℕ) + 1 : ℕ) : ℤ)), zpow_mul, zpow_natCast]
  refine ⟨fun φ h => h.1, ρ, n, (r.table n).e,
    fun i j => if (i : ℕ) + 1 = n then χ' j else (((i : ℕ) + 1 : ℕ) : ℤ) * χ j,
    fun z => ?_, ?_⟩
  · have hz := (hR _).2 ⟨z, rfl⟩
    obtain ⟨φ, hφ1, hφ⟩ := exists_t hn hr hc (hrel hz)
    exact ⟨φ, ⟨hφ1, _, hz, hφ⟩, key z φ hφ⟩
  · rintro φ ⟨-, p, hp, hφ⟩
    obtain ⟨z, rfl⟩ := (hR p).1 hp
    exact ⟨z, key z φ hφ⟩

/-- Theorem (gs:thm:toral): `T` is a torus. -/
theorem isTorus_torus (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n) :
    IsTorus (r.table n).parity (torus r n c) := by
  have hb := Case.bound hr hc
  have hle := Case.torusSub_le (K := K) hn hb
  have hcurve : ∀ u v : ℕ, Case.curve K u v ≤ c.relSub K n →
      IsTorus (r.table n).parity (diagSub (r.table n) (Case.curve K u v)) := fun u v h => by
    refine isTorus_diagSub (ρ := 1) hn hr hc (fun _ => (u : ℤ)) (fun _ => (v : ℤ)) (fun p => ?_) h
    rw [Case.mem_curve]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z 0, by simp⟩
  have hbot : IsTorus (r.table n).parity (diagSub (r.table n) ⊥) := by
    refine isTorus_diagSub (ρ := 0) hn hr hc Fin.elim0 Fin.elim0 (fun p => ?_) bot_le
    rw [Subgroup.mem_bot]
    simp [Prod.ext_iff]
  unfold torus
  cases c with
  | A =>
    refine isTorus_diagSub (ρ := 2) hn hr hc ![1, 0] ![0, 1] (fun p => ?_) hle
    exact ⟨fun _ => ⟨![p.1, p.2], by simp⟩, fun _ => trivial⟩
  | B => exact hcurve _ _ hle
  | C => exact hcurve _ _ hle
  | D =>
    rcases Nat.even_or_odd n with he | ho
    · rw [Case.torusSub_D_even he] at hle ⊢
      exact hcurve _ _ hle
    · rw [Case.torusSub_D_odd ho] at hle ⊢
      exact hcurve _ _ hle
  | E => exact hcurve _ _ hle
  | F => exact hbot
  | G => exact hbot

/-! ### Maximality of `T` -/

section General

variable {c : ℕ → ℕ → ℕ} {p : ℕ → ZMod 2} {q : ZMod 2} {l₁ l₂ ω : K} {s : ℕ}

local notation "T" => extTable K n c p q l₁ l₂ ω s

/-- The coordinates of `e_1 x`. -/
theorem Adm.coord_one_mul (h : Adm K n c p q l₁ l₂ ω s) (x : (T).Alg) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 < n) : (T).coord (k + 1) ((T).vec 1 * x) = (T).coord k x := by
  have hn := h.hn
  have : (T).coord (k + 1) ∘ₗ LinearMap.mulLeft K ((T).vec 1) = (T).coord k := by
    refine Table.hom_ext fun j hj hjn => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, Table.coord_vec]
    rcases hjn.lt_or_eq with hjn | rfl
    · by_cases h1 : 1 + j < n
      · rw [ext_mul _ _ _ _ _ _ _ le_rfl hj h1, h.c_one j hj, Nat.cast_one, one_smul,
          Table.coord_vec]
        refine if_congr ?_ rfl rfl
        omega
      · rw [ext_mul_eq_zero _ _ _ _ _ _ _ (by omega) hjn (by omega), map_zero,
          ite_eq_right (by omega)]
    · rw [ext_mul_last _ _ _ _ _ _ _ (by omega), map_zero, ite_eq_right (by omega)]
  exact LinearMap.congr_fun this x

/-- An automorphism which commutes with a generic `t_{a,b}` is diagonal. -/
theorem Adm.mem_D_of_commute (h : Adm K n c p q l₁ l₂ ω s) {σ t : (T).Alg ≃ₐ[K] (T).Alg}
    (hσ : σ ∈ superAut (T).parity) {a b : K} (ht : IsDiag t a b) (hc : σ * t = t * σ)
    (h1 : ∀ k, 2 ≤ k → k ≤ n - 1 → a ^ k ≠ a) (h2 : b ≠ a) (h3 : a ^ (n - 1) ≠ b) :
    σ ∈ D T := by
  have hn := h.hn
  have hst : ∀ v, σ (t v) = t (σ v) := fun v => by
    rw [← AlgEquiv.mul_apply, hc, AlgEquiv.mul_apply]
  have e1 : σ ((T).vec 1) = (T).coord 1 (σ ((T).vec 1)) • (T).vec 1 := by
    refine Table.ext_coord _ fun k hk hkn => ?_
    rw [map_smul, Table.coord_vec, smul_eq_mul]
    rcases hk.eq_or_lt with rfl | hk'
    · rw [ite_eq_left ⟨le_rfl, hkn, rfl⟩, mul_one]
    · rw [ite_eq_right (by omega), mul_zero]
      by_contra hne
      have e := congrArg ((T).coord k) (hst ((T).vec 1))
      rw [ht.1 1 le_rfl (by omega), ht.coord, map_smul, map_smul, pow_one, smul_eq_mul] at e
      have e := mul_right_cancel₀ hne e
      unfold Fil.eig at e
      split_ifs at e
      · exact h2 e.symm
      · exact h1 k hk' (by omega) e.symm
  have hl := (h.aut_coord σ).1
  have e2 : σ ((T).vec n) = (T).coord n (σ ((T).vec n)) • (T).vec n := by
    have e0 : (T).vec 1 * σ ((T).vec n) = 0 := by
      have := congrArg σ (ext_mul_last c p q l₁ l₂ ω s (by omega : 1 < n))
      rw [map_mul, map_zero, e1, smul_mul_assoc] at this
      exact (smul_eq_zero.1 this).resolve_left hl
    refine Table.ext_coord _ fun k hk hkn => ?_
    rw [map_smul, Table.coord_vec, smul_eq_mul]
    obtain hk' | rfl | rfl : k + 1 < n ∨ k = n - 1 ∨ k = n := by omega
    · rw [ite_eq_right (by omega), mul_zero, ← h.coord_one_mul _ hk hk', e0, map_zero]
    · rw [ite_eq_right (by omega), mul_zero]
      by_contra hne
      have e := congrArg ((T).coord (n - 1)) (hst ((T).vec n))
      rw [ht.2, ht.coord, map_smul, map_smul, smul_eq_mul] at e
      have e := mul_right_cancel₀ hne e
      rw [Fil.eig, ite_eq_right (by omega)] at e
      exact h3 e.symm
    · rw [ite_eq_left ⟨hk, le_rfl, rfl⟩, mul_one]
  obtain ⟨a', b', -, -, h4, -⟩ := h.isDiag_of_apply e1 e2
  exact h4.mem_D hσ

end General

theorem isSuperalgebra (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) :
    IsSuperalgebra (r.table n).parity := (list_isFiliform hn hr).1.isSuperalgebra

theorem mem_D_of_commute (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {σ t : (r.table n).Alg ≃ₐ[K] (r.table n).Alg} (hσ : σ ∈ superAut (r.table n).parity) {a b : K}
    (ht : IsDiag t a b) (hc : σ * t = t * σ) (h1 : ∀ k, 2 ≤ k → k ≤ n - 1 → a ^ k ≠ a) (h2 : b ≠ a)
    (h3 : a ^ (n - 1) ≠ b) : σ ∈ D (r.table n) := by
  have h := adm hn hr
  have hT := r.table_eq n
  generalize r.table n = T at hT σ t ⊢
  subst hT
  exact h.mem_D_of_commute hσ ht hc h1 h2 h3

/-- A torus containing a generic `t_{a,b}`, `a = 2^u`, `b = 2^v`, consists of diagonal
automorphisms. -/
theorem le_D_of_generic (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {S : Subgroup ((r.table n).Alg ≃ₐ[K] (r.table n).Alg)} (hS : IsTorus (r.table n).parity S)
    (hTS : torus r n c ≤ S) {u v : ℕ}
    (huv : (Units.mk0 (2 : K) two_ne_zero ^ u, Units.mk0 (2 : K) two_ne_zero ^ v) ∈
      c.torusSub K n)
    (hu : 1 ≤ u) (h1 : v ≠ u) (h2 : u * (n - 1) ≠ v) : S ≤ D (r.table n) := by
  intro σ hσ
  obtain ⟨t, ht1, ht⟩ := exists_t hn hr hc (Case.torusSub_le hn (Case.bound hr hc) huv)
  have htS : t ∈ S := hTS ⟨ht1, _, huv, ht⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at ht
  refine mem_D_of_commute hn hr (hS.1 hσ) ht (hS.commute hσ htS) (fun k hk _ h => ?_)
    (fun h => h1 (two_pow_inj h)) fun h => h2 (two_pow_inj (K := K) (by rw [pow_mul]; exact h))
  rw [← pow_mul] at h
  have := two_pow_inj h
  have h3 : u * 2 ≤ u * k := Nat.mul_le_mul_left u hk
  omega

/-- A torus of diagonal automorphisms lies in `{t_{a,a^m}}` if the relations between the degrees
give `y = m x` in every free abelian group. -/
theorem le_curve_of_free (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {S : Subgroup ((r.table n).Alg ≃ₐ[K] (r.table n).Alg)} (hS : IsTorus (r.table n).parity S)
    (hSD : S ≤ D (r.table n)) {m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hfree : ∀ (ρ : ℕ) (x y : Fin ρ → ℤ), c.Rel n x y → y = m • x) :
    S ≤ diagSub (r.table n) (Case.curve K 1 m) := by
  intro s hs
  obtain ⟨ρ, Γ, hΓ⟩ := hS.exists_weight_grading (isSuperalgebra hn hr)
  choose! l hl using fun q (hq : q ∈ S) => (hSD hq).2
  obtain ⟨x, -, hx⟩ := hΓ.exists_mem (vec_ne_zero (T := r.table n) le_rfl (by omega))
    (μ := fun q => l q 1) fun q hq => hl q hq 1 le_rfl (by omega)
  obtain ⟨y, hyS, hy⟩ := hΓ.exists_mem (vec_ne_zero (T := r.table n) (by omega) le_rfl)
    (μ := fun q => l q n) fun q hq => hl q hq _ (by omega) le_rfl
  obtain ⟨hd, hrel⟩ := degrees_of_homogeneous hn hr hx hy
  have hxy := hfree ρ x y ((Case.relXY_iff hc x y).1 hrel)
  have hm' := hd m hm hmn.le
  rw [deg_of_lt x y hmn, ← hxy] at hm'
  obtain ⟨χ, hχ⟩ := hΓ y hyS
  obtain ⟨h1, a, b, -, hab⟩ := (mem_D_iff hn hr).1 (hSD hs)
  have e1 : (a : K) ^ m = χ s := smul_left_injective K (vec_ne_zero (T := r.table n) hm hmn.le)
    ((hab.1 m hm hmn).symm.trans ((hχ _).1 hm' s hs))
  have e2 : (b : K) = χ s := smul_left_injective K (vec_ne_zero (T := r.table n) (by omega) le_rfl)
    (hab.2.symm.trans ((hχ _).1 hy s hs))
  exact ⟨h1, (a, b), Case.mem_curve_one.2 (Units.ext (by simp [e1, e2])), hab⟩

/-- In the cases (F), (G) every torus is trivial. -/
theorem torus_eq_bot (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    (hFG : c = .F ∨ c = .G) {S : Subgroup ((r.table n).Alg ≃ₐ[K] (r.table n).Alg)}
    (hS : IsTorus (r.table n).parity S) : S = ⊥ := by
  obtain ⟨ρ, Γ, hΓ⟩ := hS.exists_weight_grading (isSuperalgebra hn hr)
  obtain ⟨φ, hφ, x, y, hx, hy, -, -, hx', hy'⟩ := exists_normal_form hn hr Γ
  have h1 := hx' 1 le_rfl (by omega)
  rw [one_nsmul] at h1
  obtain ⟨-, hrel⟩ := degrees_of_homogeneous hn hr h1 hy'
  obtain ⟨rfl, rfl⟩ := Case.rel_FG_free hn (Case.bound hr hc) hFG ((Case.relXY_iff hc x y).1 hrel)
  have htop : ∀ v, v ∈ Γ.comp 0 := by
    intro v
    have h2 : ∀ w, φ w ∈ Γ.comp 0 := by
      intro w
      have hw : w ∈ Submodule.span K ((r.table n).vec '' Set.Icc 1 n) := by
        rw [Table.span_vec_eq_top]; trivial
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, hk, rfl⟩ := hw
        rcases hk.2.lt_or_eq with hkn | rfl
        · have := hx k hk.1 (by omega)
          rwa [smul_zero] at this
        · exact hy
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul d a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    have := h2 (φ.symm v)
    rwa [φ.apply_symm_apply] at this
  have hsupp : (0 : Fin ρ → ℤ) ∈ Γ.support := fun h0 =>
    vec_ne_zero (T := r.table n) (k := 1) le_rfl (by omega)
      ((Submodule.mem_bot K).1 (h0 ▸ htop _))
  obtain ⟨χ, hχ⟩ := hΓ 0 hsupp
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  have hs : ∀ v, σ v = χ σ • v := fun v => (hχ v).1 (htop v) σ hσ
  have h11 : (r.table n).vec 1 * (r.table n).vec 1 = (r.table n).vec 2 := by
    have h := products hn hr
    rw [h.2.2.2 2 (by omega) (by omega)]
    rfl
  have e := congrArg σ h11
  rw [map_mul, hs, hs, smul_mul_smul_comm, h11] at e
  have e := smul_left_injective K (vec_ne_zero (T := r.table n) (by omega) (by omega)) e
  have hχ0 : χ σ ≠ 0 := by
    intro h0
    have := hs ((r.table n).vec 1)
    rw [h0, zero_smul, map_eq_zero_iff σ σ.injective] at this
    exact vec_ne_zero le_rfl (by omega) this
  have hχ1 : χ σ = 1 := mul_right_cancel₀ hχ0 (by rw [one_mul]; exact e)
  refine AlgEquiv.ext fun v => ?_
  rw [hs, hχ1, one_smul]
  rfl

/-- Theorem (gs:thm:toral): `T` is a maximal torus of `Aut(Z)`. -/
theorem isMaximalTorus_torus (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n) :
    IsMaximalTorus (r.table n).parity (torus r n c) := by
  have hb := Case.bound hr hc
  refine ⟨isTorus_torus hn hr hc, fun S hS hTS => le_antisymm ?_ hTS⟩
  cases c with
  | A =>
    rw [torus_eq_D hn hr hc (Or.inl rfl)]
    exact le_D_of_generic hn hr hc hS hTS (u := 1) (v := 0) trivial le_rfl (by omega) (by omega)
  | B =>
    rw [torus_eq_D hn hr hc (Or.inr (Or.inl rfl))]
    exact le_D_of_generic hn hr hc hS hTS (u := 1) (v := n - 2) (Case.mem_curve.2 ⟨_, rfl⟩) le_rfl
      (by omega) (by omega)
  | C =>
    rw [torus_eq_D hn hr hc (Or.inr (Or.inr (Or.inl rfl)))]
    exact le_D_of_generic hn hr hc hS hTS (u := 1) (v := n - 3) (Case.mem_curve.2 ⟨_, rfl⟩) le_rfl
      (by omega) (by omega)
  | D =>
    rcases Nat.even_or_odd n with he | ho
    · rw [torus_eq_D hn hr hc (Or.inr (Or.inr (Or.inr ⟨rfl, he⟩)))]
      rw [Nat.even_iff] at he
      exact le_D_of_generic hn hr hc hS hTS (u := 2) (v := n - 1) (by
        rw [Case.torusSub_D_even (Nat.even_iff.2 he)]
        exact Case.mem_curve.2 ⟨_, rfl⟩) (by omega) (by omega) (by omega)
    · have hSD := le_D_of_generic hn hr hc hS hTS (u := 1) (v := (n - 1) / 2) (by
        rw [Case.torusSub_D_odd ho]
        exact Case.mem_curve.2 ⟨_, rfl⟩) le_rfl (by omega) (by omega)
      rw [torus, Case.torusSub_D_odd ho]
      exact le_curve_of_free hn hr hc hS hSD (by omega) (by omega)
        fun ρ x y h => Case.rel_D_free ho h
  | E =>
    have he : n % 2 = 0 := Nat.even_iff.1 hb
    have hSD := le_D_of_generic hn hr hc hS hTS (u := 1) (v := (n - 2) / 2)
      (Case.mem_curve.2 ⟨_, rfl⟩) le_rfl (by omega) (by omega)
    exact le_curve_of_free hn hr hc hS hSD (by omega) (by omega) fun ρ x y h => Case.rel_E_free hb h
  | F => rw [torus_eq_bot hn hr hc (Or.inl rfl) hS]; exact bot_le
  | G => rw [torus_eq_bot hn hr hc (Or.inr rfl) hS]; exact bot_le

/-! ### Toral gradings -/

section Toral

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A toral diagonal grading is a coarsening of a partition defined by a pair of elements of a free
abelian group. -/
theorem exists_free (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) (hc : r ∈ c.members K n)
    {Γ : Grading (r.table n).parity G} {x y : G} (h : HasDegrees Γ x y) (hΓ : Γ.IsToral) :
    ∃ (ρ : ℕ) (u v : Fin ρ → ℤ), c.Rel n u v ∧ ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      deg n u v i = deg n u v j → deg n x y i = deg n x y j := by
  obtain ⟨ρ, Δ, hΔ⟩ := hΓ.exists_free_refinement (isSuperalgebra hn hr)
  obtain ⟨φ, hφ, u, v, hu, hv, -, -, hu', hv'⟩ := exists_normal_form hn hr Δ
  have h1 := hu' 1 le_rfl (by omega)
  rw [one_nsmul] at h1
  obtain ⟨-, hrel⟩ := degrees_of_homogeneous hn hr h1 hv'
  have hdeg : ∀ i, 1 ≤ i → i ≤ n → φ ((r.table n).vec i) ∈ Δ.comp (deg n u v i) := by
    intro i hi hin
    rcases hin.lt_or_eq with hin | rfl
    · rw [deg_of_lt u v hin]; exact hu i hi (by omega)
    · rw [deg_last]; exact hv
  have hne : ∀ i, 1 ≤ i → i ≤ n → (r.table n).coord i (φ ((r.table n).vec i)) ≠ 0 := by
    intro i hi hin
    have := aut_diag_ne_zero hn hr φ hφ ⟨i - 1, by omega⟩
    rw [Table.repr_e, ← Table.vec_succ] at this
    simpa only [Nat.sub_add_cancel hi] using this
  refine ⟨ρ, u, v, (Case.relXY_iff hc u v).1 hrel, fun i j hi hin hj hjn hij => ?_⟩
  obtain ⟨g, hg⟩ := hΔ (deg n u v i)
  rw [h.deg_eq (hg (hdeg i hi hin)) hi hin (hne i hi hin),
    h.deg_eq (hg (hij ▸ hdeg j hj hjn)) hj hjn (hne j hj hjn)]

/-- Every partition of the toral list is produced by one element of `T`. -/
theorem exists_mem_torusSub [IsAlgClosed K] (hn : 5 ≤ n) (hb : c.Bound n) {d : ℕ} {o : Option ℕ}
    (h : (d, o) ∈ c.toralCodes n) : ∃ p ∈ c.torusSub K n,
      HasCode n (Additive.ofMul p.1) (Additive.ofMul p.2) d o := by
  have hline : ∀ s, 1 ≤ s → s ≤ n - 1 → (d, o) ∈ Case.line n s → ∃ p ∈ Case.curve K 1 s,
      HasCode n (Additive.ofMul p.1) (Additive.ofMul p.2) d o := by
    rintro s hs hsn (h | ⟨d', hd, hdn, h⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · obtain ⟨a, ha⟩ := Fil.exists_addOrderOf K 0
      exact ⟨(a, a ^ s), Case.mem_curve_one.2 rfl,
        Fil.hasCode_some (Nat.zero_le _) ha hs hsn (by simp) rfl⟩
    · obtain ⟨a, ha⟩ := Fil.exists_addOrderOf K d
      obtain ⟨b1, b2, b3⟩ := br_spec s hd
      exact ⟨(a, a ^ s), Case.mem_curve_one.2 rfl,
        Fil.hasCode_some hdn ha b1 (by omega) (fun _ => b2)
          ((Fil.chain_of_order ha _ _).2 b3.symm)⟩
  have hone : ∃ p ∈ (⊥ : Subgroup (Kˣ × Kˣ)),
      HasCode n (Additive.ofMul p.1) (Additive.ofMul p.2) 1 (some 1) :=
    ⟨1, rfl, Fil.hasCode_some (by omega) (by simp) le_rfl (by omega) (by simp) (by simp)⟩
  cases c with
  | A =>
    obtain ⟨G, _, x, y, -, ho⟩ := Case.exists_of_mem_codes hn hb h
    obtain ⟨a, b, hab⟩ := F1.exists_t_of_code (K := K) ho
    exact ⟨(a, b), trivial, hab⟩
  | B => exact hline _ (by omega) (by omega) h
  | C => exact hline _ (by omega) (by omega) h
  | D =>
    rcases Nat.even_or_odd n with he | ho
    · rw [Case.toralCodes_D_even he] at h
      rw [Case.torusSub_D_even he]
      have he' := Nat.even_iff.1 he
      have hc2 : ∀ a : Kˣ, (a ^ 2, a ^ (n - 1)) ∈ Case.curve K 2 (n - 1) := fun a =>
        Case.mem_curve.2 ⟨a, rfl⟩
      have hodd : ∀ {m : ℕ} {a : Kˣ}, Odd m → addOrderOf (Additive.ofMul a) = m →
          addOrderOf (Additive.ofMul (a ^ 2)) = m := by
        intro m a hm ha
        rw [ofMul_pow, addOrderOf_nsmul' _ two_ne_zero, ha,
          (Nat.coprime_two_right.2 hm).gcd_eq_one, Nat.div_one]
      rcases h with (⟨d', hd, h⟩ | ⟨d', k, hd, hdn, hk, hkd, h2, h⟩) | h | ⟨hodd, h⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · obtain ⟨a, ha⟩ := Fil.exists_addOrderOf K (2 * d)
        exact ⟨_, hc2 a, Fil.hasCode_double he (by omega) hd ha rfl rfl⟩
      · have hdo : Odd d := by
          by_contra hde
          exact not_modEq_of_even (Nat.not_odd_iff_even.1 hde)
            (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1)) h2
        obtain ⟨a, ha⟩ := Fil.exists_addOrderOf K d
        refine ⟨_, hc2 a, Fil.hasCode_some hdn (hodd hdo ha) hk (by omega) (fun _ => hkd) ?_⟩
        change (n - 1) • Additive.ofMul a = k • 2 • Additive.ofMul a
        rw [← mul_nsmul, Fil.chain_of_order ha]
        exact h2.symm
      · obtain ⟨a, ha⟩ := Fil.exists_addOrderOf K (n - 1)
        refine ⟨_, hc2 a, Fil.hasCode_order_pred (by omega)
          (hodd (Nat.odd_iff.2 (by omega)) ha) ?_⟩
        change (n - 1) • Additive.ofMul a = 0
        rw [← ha, addOrderOf_nsmul_eq_zero]
      · exact absurd he (Nat.not_even_iff_odd.2 hodd)
    · rw [Case.toralCodes_D_odd ho] at h
      rw [Case.torusSub_D_odd ho]
      exact hline _ (by omega) (by omega) h
  | E => exact hline _ (by omega) (by omega) h
  | F => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hone
  | G => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hone

/-- Theorem (gs:thm:toral): a diagonal grading of `Z` is toral iff its partition belongs to the list
`Case.toralCodes`. -/
theorem Coded.isToral_iff [IsAlgClosed K] (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (hc : r ∈ c.members K n) {Γ : Grading (r.table n).parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) : Γ.IsToral ↔ (d, o) ∈ c.toralCodes n := by
  have hb := Case.bound hr hc
  constructor
  · intro hΓ
    have hmem := h.mem_codes hn hr hc
    obtain ⟨x, y, h, ho⟩ := h
    obtain ⟨ρ, u, v, hrel, huv⟩ := exists_free hn hr hc h hΓ
    have hhalf : ∀ m, 1 ≤ m → m < n → v = m • u → (d, o) ∈ Case.line n m := by
      intro m hm hmn hv
      refine Case.mem_line hm (by omega) ho ?_
      have := huv n m (by omega) le_rfl hm hmn.le (by rw [deg_last, deg_of_lt u v hmn, hv])
      rwa [deg_last, deg_of_lt x y hmn] at this
    have hone : u = 0 ∧ v = 0 → (d, o) = (1, some 1) := by
      rintro ⟨rfl, rfl⟩
      have h0 : ∀ i, deg n (0 : Fin ρ → ℤ) 0 i = 0 := fun i => by simp [deg]
      have h1 := huv 1 2 le_rfl (by omega) (by omega) (by omega) (by rw [h0, h0])
      have h2 := huv 1 n le_rfl (by omega) (by omega) le_rfl (by rw [h0, h0])
      rw [deg_of_lt x y (by omega), deg_of_lt x y (by omega), one_nsmul, two_nsmul] at h1
      obtain rfl := left_eq_add.1 h1
      rw [deg_of_lt _ y (by omega), deg_last, one_nsmul] at h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ho.unique (Fil.hasCode_some (d := 1) (k := 1) (by omega) (by simp) le_rfl
        (by omega) (by simp) (by simp)) fun _ _ _ _ _ _ => Iff.rfl
      rfl
    cases c with
    | D =>
      rcases Nat.even_or_odd n with he | hodd
      · rwa [Case.toralCodes_D_even he]
      · rw [Case.toralCodes_D_odd hodd]
        exact hhalf _ (by omega) (by omega) (Case.rel_D_free hodd hrel)
    | E => exact hhalf _ (by omega) (by omega) (Case.rel_E_free hb hrel)
    | F => exact hone (Case.rel_FG_free hn hb (Or.inl rfl) hrel)
    | G => exact hone (Case.rel_FG_free hn hb (Or.inr rfl) hrel)
    | _ => exact hmem
  · intro hmem
    obtain ⟨p, hp, hcode⟩ := exists_mem_torusSub (K := K) hn hb hmem
    obtain ⟨φ, hφ1, hφ⟩ := exists_t hn hr hc (Case.torusSub_le hn hb hp)
    refine ⟨_, isTorus_torus hn hr hc, {φ}, ?_, h.isEigenDecomposition hφ hcode⟩
    rw [Set.singleton_subset_iff]
    exact ⟨hφ1, p, hp, hφ⟩

/-- Theorem (gs:thm:toral): a grading of `Z` is toral iff it is equivalent to a diagonal grading
with a partition from the list `Case.toralCodes`. -/
theorem isToral_iff [IsAlgClosed K] (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (hc : r ∈ c.members K n) (Γ : Grading (r.table n).parity G) :
    Γ.IsToral ↔ ∃ z ∈ c.toralCodes n, ∃ Γ' : Grading (r.table n).parity G,
      Coded Γ' z.1 z.2 ∧ Γ.Equivalent Γ' := by
  constructor
  · intro h
    obtain ⟨Γ', d, o, h1, h2⟩ := exists_coded hn hr Γ
    exact ⟨(d, o), (h2.isToral_iff hn hr hc).1 (.of_equivalent h1.symm h), Γ', h2, h1⟩
  · rintro ⟨z, hz, Γ', h1, h2⟩
    exact .of_equivalent h2 ((h1.isToral_iff hn hr hc).2 hz)

/-- Theorem (gs:thm:toral): in the cases (A), (B), (C) and in the case (D) for even `n` all gradings
are toral. -/
theorem isToral_of_case [IsAlgClosed K] (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (hc : r ∈ c.members K n) (h : c = .A ∨ c = .B ∨ c = .C ∨ c = .D ∧ Even n)
    (Γ : Grading (r.table n).parity G) : Γ.IsToral := by
  obtain ⟨Γ', d, o, h1, h2⟩ := exists_coded hn hr Γ
  refine .of_equivalent h1 ((h2.isToral_iff hn hr hc).2 ?_)
  have := h2.mem_codes hn hr hc
  rcases h with rfl | rfl | rfl | ⟨rfl, he⟩
  · exact this
  · exact this
  · exact this
  · rwa [Case.toralCodes_D_even he]

/-- Theorem (gs:thm:toral): in the cases (F), (G) only the trivial grading is toral. -/
theorem isToral_iff_trivial [IsAlgClosed K] (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    (hc : r ∈ c.members K n) (h : c = .F ∨ c = .G) (Γ : Grading (r.table n).parity G) :
    Γ.IsToral ↔ ∃ g, Γ.comp g = ⊤ := by
  have key : ∀ z, z ∈ c.toralCodes n ↔ z = (1, some 1) := by
    intro z
    rcases h with rfl | rfl <;> exact Iff.rfl
  rw [isToral_iff hn hr hc]
  constructor
  · rintro ⟨z, hz, Γ', h1, h2⟩
    rw [(key z).1 hz] at h1
    obtain ⟨g, hg⟩ := (coded_one_iff hn hr).1 h1
    obtain ⟨φ, -, σ, hσ⟩ := h2.symm
    have hgs : g ∈ Γ'.support := fun h0 => by
      rw [hg] at h0
      exact vec_ne_zero (T := r.table n) (k := 1) le_rfl (by omega)
        ((Submodule.mem_bot K).1 (h0 ▸ Submodule.mem_top))
    refine ⟨σ ⟨g, hgs⟩, ?_⟩
    rw [← hσ ⟨g, hgs⟩, hg, Submodule.map_top, LinearMap.range_eq_top]
    exact φ.surjective
  · intro hg
    exact ⟨(1, some 1), (key _).2 rfl, Γ, (coded_one_iff hn hr).2 hg, .refl Γ⟩

end Toral

end SFil

end ZinbielGradings
