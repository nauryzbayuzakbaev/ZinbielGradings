import ZinbielGradings.SuperFil.Transfer

/-!
# Isomorphisms between the superalgebras `E`, `A`, `B`, `C`, `D` (Section 5.5)

Proposition (fs:prop:iso) and Corollary (fs:cor:orbits).  In the formulas `N = n - 1`.
-/

open Module

namespace ZinbielGradings

variable {K : Type*} [Field K] {n : ℕ}

/-! ### The families as instances of `ExtData` -/

theorem exists_extE (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    (hn : 5 ≤ n) (hc : ∀ j, 1 ≤ j → c 1 j = 1) (hs : 2 ≤ s) (hsn : s < n)
    (hP : IsZinbielSuperalgebra (extTable K n c p q l₁ l₂ ω s).parity) :
    ∃ (E : ℕ → (extTable K n c p q l₁ l₂ ω s).Alg) (f : (extTable K n c p q l₁ l₂ ω s).Alg),
      ExtData (extTable K n c p q l₁ l₂ ω s).parity n E f l₁ l₂ ω s ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (c i j : K) • E (i + j)) ∧
      (∀ k, 1 ≤ k → k < n → E k ∈ (extTable K n c p q l₁ l₂ ω s).parity (p k)) ∧
      f ∈ (extTable K n c p q l₁ l₂ ω s).parity q := by
  refine ⟨extE c p q l₁ l₂ ω s, _, extTable_extData _ _ _ _ _ _ _ hn hc hs hsn hP,
    fun i j hi hj => extE_mul _ _ _ _ _ _ _ hi hj, fun k hk hkn => ?_,
    ext_last_mem_parity _ _ _ _ _ _ _ (by omega)⟩
  rw [extE_of_lt _ _ _ _ _ _ _ hkn]
  exact ext_vec_mem_parity _ _ _ _ _ _ _ hk hkn

theorem famE_extData (hn : 5 ≤ n) (α : K) :
    ∃ (E : ℕ → (famE K n α).Alg) (f : (famE K n α).Alg),
      ExtData (famE K n α).parity n E f 0 0 α (n - 1) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNF i j : K) • E (i + j)) ∧
      (∀ k, 1 ≤ k → k < n → E k ∈ (famE K n α).parity 0) ∧ f ∈ (famE K n α).parity 1 :=
  exists_extE _ _ _ _ _ _ _ hn (fun j _ => cNF_one j) (by omega) (by omega)
    (famE_isZinbielSuperalgebra hn α)

theorem famA_extData (hn : 5 ≤ n) (hp : Even n) (l : K) :
    ∃ (E : ℕ → (famA K n l).Alg) (f : (famA K n l).Alg),
      ExtData (famA K n l).parity n E f l 0 0 (n - 1) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j)) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → E k ∈ (famA K n l).parity k) ∧ f ∈ (famA K n l).parity 0 :=
  exists_extE _ _ _ _ _ _ _ hn cNFs_one' (by omega) (by omega)
    (famA_isZinbielSuperalgebra hn hp l)

theorem famB_extData (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    ∃ (E : ℕ → (famB K n l ω).Alg) (f : (famB K n l ω).Alg),
      ExtData (famB K n l ω).parity n E f 0 l ω (n - 1) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j)) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → E k ∈ (famB K n l ω).parity k) ∧ f ∈ (famB K n l ω).parity 0 :=
  exists_extE _ _ _ _ _ _ _ hn cNFs_one' (by omega) (by omega)
    (famB_isZinbielSuperalgebra hn hp l ω)

theorem famC_extData (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    ∃ (E : ℕ → (famC K n l ω).Alg) (f : (famC K n l ω).Alg),
      ExtData (famC K n l ω).parity n E f l 0 ω (n - 1) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j)) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → E k ∈ (famC K n l ω).parity k) ∧ f ∈ (famC K n l ω).parity 1 :=
  exists_extE _ _ _ _ _ _ _ hn cNFs_one' (by omega) (by omega)
    (famC_isZinbielSuperalgebra hn hp l ω)

theorem famD_extData (hn : 5 ≤ n) (hp : Even n) (l ω : K) :
    ∃ (E : ℕ → (famD K n l ω).Alg) (f : (famD K n l ω).Alg),
      ExtData (famD K n l ω).parity n E f 0 l ω (n - 2) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j)) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → E k ∈ (famD K n l ω).parity k) ∧ f ∈ (famD K n l ω).parity 1 :=
  exists_extE _ _ _ _ _ _ _ hn cNFs_one' (by omega) (by omega)
    (famD_isZinbielSuperalgebra hn hp l ω)

/-! ### The formulas for a given isomorphism -/

section Transfer

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A] {P : ZMod 2 → Submodule K A} {E : ℕ → A} {f : A}

theorem famE_transfer (hn : 5 ≤ n) {α α' : K} (h : ExtData P n E f 0 0 α (n - 1))
    (φ : (famE K n α').Alg ≃ₐ[K] A) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ α' * a ^ (n - 1) = b ^ 2 * α := by
  obtain ⟨a, r, hX⟩ := h.decomp (φ ((famE K n α').vec 1))
  obtain ⟨d, b, hY⟩ := h.decomp (φ ((famE K n α').vec n))
  obtain ⟨ha, hb, h1, -⟩ := ext_transfer _ _ _ _ _ _ _ h hn (by omega) (by omega) (by omega)
    (fun j _ => cNF_one j) φ hX hY
  exact ⟨a, b, ha, hb, h1⟩

theorem famA_transfer (hn : 5 ≤ n) {l l' : K} (h : ExtData P n E f l 0 0 (n - 1))
    (φ : (famA K n l').Alg ≃ₐ[K] A) {a b r d : K}
    (hX : φ ((famA K n l').vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hY : φ ((famA K n l').vec n) - (d • E 1 + b • f) ∈ leftPow K A 2) :
    a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l := by
  obtain ⟨ha, hb, -, κ, hκ, hκ', -⟩ := ext_transfer _ _ _ _ _ _ _ h hn (by omega) (by omega)
    (by omega) cNFs_one' φ hX hY
  have h1 := ext_transfer_one _ _ _ _ _ h hn cNFs_one' φ hX hκ'
  rw [mul_zero, add_zero] at hκ
  rw [(mul_eq_zero.1 hκ).resolve_right ha, mul_zero, mul_zero, zero_smul, add_zero,
    add_zero] at h1
  exact ⟨ha, hb, h.smul_inj hn h1⟩

theorem famB_transfer (hn : 5 ≤ n) {l ω l' ω' : K} (h : ExtData P n E f 0 l ω (n - 1))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (φ : (famB K n l' ω').Alg ≃ₐ[K] A) {a b r d : K}
    (hX : φ ((famB K n l' ω').vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hY : φ ((famB K n l' ω').vec n) - (d • E 1 + b • f) ∈ leftPow K A 2) :
    a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a ^ 2 * b * l ∧ ω' * a ^ (n - 1) = b ^ 2 * ω := by
  obtain ⟨ha, hb, h1, κ, -, -, h2⟩ := ext_transfer _ _ _ _ _ _ _ h hn (by omega) (by omega)
    (by omega) cNFs_one' φ hX hY
  rw [hE _ _ (by omega) (by omega), h.zero (n - 1 - 1 + 2) (by omega), smul_zero, smul_zero,
    add_zero] at h2
  exact ⟨ha, hb, h.smul_inj hn h2, h1⟩

theorem famC_transfer (hn : 5 ≤ n) (hp : Odd n) {l ω l' ω' : K}
    (h : ExtData P n E f l 0 ω (n - 1))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (φ : (famC K n l' ω').Alg ≃ₐ[K] A) {a b r d : K}
    (hX : φ ((famC K n l' ω').vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hY : φ ((famC K n l' ω').vec n) - (d • E 1 + b • f) ∈ leftPow K A 2) :
    a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l ∧ ω' * a ^ (n - 1) = b ^ 2 * ω := by
  obtain ⟨ha, hb, h0, κ, hκ, hκ', -⟩ := ext_transfer _ _ _ _ _ _ _ h hn (by omega) (by omega)
    (by omega) cNFs_one' φ hX hY
  have h1 := ext_transfer_one _ _ _ _ _ h hn cNFs_one' φ hX hκ'
  rw [hE _ _ (by omega) le_rfl, cNFs_one_right (by omega),
    ite_eq_left (by rw [Nat.odd_iff] at hp; omega), Nat.cast_one, one_smul,
    show n - 2 + 1 = n - 1 by omega, ← add_smul] at h1
  refine ⟨ha, hb, (h.smul_inj hn h1).trans ?_, h0⟩
  linear_combination hκ

theorem famD_transfer [CharZero K] (hn : 5 ≤ n) (hp : Even n) {l ω l' ω' : K}
    (h : ExtData P n E f 0 l ω (n - 2))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (φ : (famD K n l' ω').Alg ≃ₐ[K] A) {a b r d : K}
    (hX : φ ((famD K n l' ω').vec 1) - (a • E 1 + r • f) ∈ leftPow K A 2)
    (hY : φ ((famD K n l' ω').vec n) - (d • E 1 + b • f) ∈ leftPow K A 2) :
    a ≠ 0 ∧ b ≠ 0 ∧
      l' * a ^ (n - 1) = a ^ 2 * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (a * b * r * ω) ∧
      ω' * a ^ (n - 2) = b ^ 2 * ω := by
  rw [Nat.even_iff] at hp
  obtain ⟨ha, hb, h1, κ, hκ, -, h2⟩ := ext_transfer _ _ _ _ _ _ _ h hn (by omega) (by omega)
    (by omega) cNFs_one' φ hX hY
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 4 := ⟨(n - 4) / 2, by omega⟩
  have hc : cNFs (2 * m + 4 - 2 - 1) 2 = m + 1 := by
    have := cNFs_odd_even' m 1 le_rfl
    rw [mul_one, Nat.choose_one_right] at this
    exact this
  rw [hE _ _ (by omega) (by omega), hc, smul_smul,
    show 2 * m + 4 - 2 - 1 + 2 = 2 * m + 4 - 1 by omega, ← add_smul] at h2
  refine ⟨ha, hb, (h.smul_inj hn h2).trans ?_, h1⟩
  have e : (((2 * m + 4 - 1 : ℕ) : K) - 1) / 2 = ((m + 1 : ℕ) : K) := by
    rw [show 2 * m + 4 - 1 = 2 * (m + 1) + 1 by omega]
    push_cast
    ring
  rw [e]
  linear_combination a * ((m + 1 : ℕ) : K) * hκ

/-! ### The isomorphism criteria without negative exponents -/

theorem famE_iso_iff_aux [CharZero K] (hn : 5 ≤ n) {α : K} (h : ExtData P n E f 0 0 α (n - 1))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNF i j : K) • E (i + j))
    (hEp : ∀ k, 1 ≤ k → k < n → E k ∈ P 0) (hf : f ∈ P 1) (α' : K) :
    SuperIsomorphic P (famE K n α').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ α' * a ^ (n - 1) = b ^ 2 * α := by
  constructor
  · intro hi
    obtain ⟨φ, -⟩ := hi.symm
    exact famE_transfer hn h φ
  · rintro ⟨a, b, ha, hb, hα⟩
    obtain ⟨φ, hφ, -⟩ := ext_superIso h.zinbiel.isSuperalgebra (by omega) h.filiform.finrank_eq
      cNF (fun _ => 0) 1 0 0 α' (n - 1) (by omega) (by omega)
      (famE_isZinbielSuperalgebra hn α').isSuperalgebra
      (fun k => a ^ k • E k) (b • f)
      (fun k hk => by rw [h.zero k hk, smul_zero]) (by
        set V := Submodule.span K (insert (b • f) ((fun k => a ^ k • E k) '' Set.Icc 1 (n - 1)))
        have h1 : ∀ k, 1 ≤ k → k ≤ n - 1 → E k ∈ V := fun k hk hkn =>
          (Submodule.smul_mem_iff _ (pow_ne_zero k ha)).1
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, ⟨hk, hkn⟩, rfl⟩))
        have h2 : f ∈ V :=
          (Submodule.smul_mem_iff _ hb).1 (Submodule.subset_span (Set.mem_insert _ _))
        have h3 : leftPow K A 2 ≤ V := by
          rw [h.leftPow_eq 2 le_rfl, Submodule.span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact h1 k (by have := hk.1; omega) hk.2
        intro x _
        obtain ⟨u, v, hx⟩ := h.decomp x
        rw [← sub_add_cancel x (u • E 1 + v • f)]
        exact add_mem (h3 hx) (add_mem (Submodule.smul_mem _ _ (h1 1 le_rfl (by omega)))
          (Submodule.smul_mem _ _ h2)))
      (fun i j hi _ hj _ => by
        rw [smul_mul_assoc, mul_smul_comm, hE i j hi hj, smul_smul, smul_smul,
          smul_smul, pow_add, mul_comm])
      (fun i hi _ => by rw [smul_mul_assoc, mul_smul_comm, h.mul_last i hi, smul_zero, smul_zero])
      (by rw [smul_mul_assoc, mul_smul_comm, h.last_one, zero_smul, zero_smul, smul_zero,
        smul_zero])
      (by rw [smul_mul_assoc, mul_smul_comm, h.last_two, zero_smul, zero_smul, smul_zero,
        smul_zero])
      (fun k hk _ => by rw [smul_mul_assoc, mul_smul_comm, h.last_mul k hk, smul_zero, smul_zero])
      (by rw [smul_mul_assoc, mul_smul_comm, h.last_last, smul_smul, smul_smul, smul_smul, hα,
        pow_two, mul_assoc])
      (fun i hi hin => Submodule.smul_mem _ _ (hEp i hi hin)) (Submodule.smul_mem _ _ hf)
    exact SuperIsomorphic.symm ⟨φ, hφ⟩

theorem ExtData.normalBasis_smul {l₁ l₂ ω : K} {s : ℕ} (h : ExtData P n E f l₁ l₂ ω s)
    (hn : 5 ≤ n) (hs : 4 ≤ s) {q : ZMod 2} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hE : E 1 ∈ P 1)
    (hf : f ∈ P q) : NormalBasis P n q (a • E 1) (b • f) := by
  have := h.normalBasis hn hs (q := q) (κ := 0) (c := 0) ha hb (by ring)
    (by rw [zero_smul, add_zero]; exact Submodule.smul_mem _ _ hE)
    (by rw [zero_smul, add_zero]; exact Submodule.smul_mem _ _ hf)
  rwa [zero_smul, zero_smul, add_zero, add_zero] at this

theorem sub_smul_mem_fst {a : K} {x : A} (hx : x = a • E 1) :
    x - (a • E 1 + (0 : K) • f) ∈ leftPow K A 2 := by
  rw [hx, zero_smul, add_zero, sub_self]
  exact Submodule.zero_mem _

theorem sub_smul_mem_snd {b : K} {x : A} (hx : x = b • f) :
    x - ((0 : K) • E 1 + b • f) ∈ leftPow K A 2 := by
  rw [hx, zero_smul, zero_add, sub_self]
  exact Submodule.zero_mem _

theorem famA_iso_iff_aux [CharZero K] (hn : 5 ≤ n) (hp : Even n) {l : K}
    (h : ExtData P n E f l 0 0 (n - 1)) (hE1 : E 1 ∈ P 1) (hf : f ∈ P 0) (l' : K) :
    SuperIsomorphic P (famA K n l').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l := by
  constructor
  · intro hi
    obtain ⟨φ, -⟩ := hi.symm
    obtain ⟨a, r, hX⟩ := h.decomp (φ ((famA K n l').vec 1))
    obtain ⟨d, b, hY⟩ := h.decomp (φ ((famA K n l').vec n))
    exact ⟨a, b, famA_transfer hn h φ hX hY⟩
  · rintro ⟨a, b, ha, hb, hl⟩
    obtain ⟨l'', φ, hφ, h1, h2⟩ := normal_A_iso hn hp h.zinbiel
      (h.normalBasis_smul hn (by omega) ha hb hE1 hf)
    obtain ⟨-, -, h3⟩ := famA_transfer hn h φ (sub_smul_mem_fst h1) (sub_smul_mem_snd h2)
    obtain rfl : l'' = l' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h3.trans hl.symm)
    exact SuperIsomorphic.symm ⟨φ, hφ⟩

theorem famB_iso_iff_aux [CharZero K] (hn : 5 ≤ n) (hp : Odd n) {l ω : K}
    (h : ExtData P n E f 0 l ω (n - 1))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (hE1 : E 1 ∈ P 1) (hf : f ∈ P 0) (l' ω' : K) :
    SuperIsomorphic P (famB K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a ^ 2 * b * l ∧
        ω' * a ^ (n - 1) = b ^ 2 * ω := by
  constructor
  · intro hi
    obtain ⟨φ, -⟩ := hi.symm
    obtain ⟨a, r, hX⟩ := h.decomp (φ ((famB K n l' ω').vec 1))
    obtain ⟨d, b, hY⟩ := h.decomp (φ ((famB K n l' ω').vec n))
    exact ⟨a, b, famB_transfer hn h hE φ hX hY⟩
  · rintro ⟨a, b, ha, hb, hl, hω⟩
    obtain ⟨l'', ω'', φ, hφ, h1, h2⟩ := normal_B_iso hn hp h.zinbiel
      (h.normalBasis_smul hn (by omega) ha hb hE1 hf)
    obtain ⟨-, -, h3, h4⟩ := famB_transfer hn h hE φ (sub_smul_mem_fst h1) (sub_smul_mem_snd h2)
    obtain rfl : l'' = l' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h3.trans hl.symm)
    obtain rfl : ω'' = ω' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h4.trans hω.symm)
    exact SuperIsomorphic.symm ⟨φ, hφ⟩

theorem famC_iso_iff_aux [CharZero K] (hn : 5 ≤ n) (hp : Odd n) {l ω : K}
    (h : ExtData P n E f l 0 ω (n - 1))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (hE1 : E 1 ∈ P 1) (hf : f ∈ P 1) (l' ω' : K) :
    SuperIsomorphic P (famC K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l ∧
        ω' * a ^ (n - 1) = b ^ 2 * ω := by
  constructor
  · intro hi
    obtain ⟨φ, -⟩ := hi.symm
    obtain ⟨a, r, hX⟩ := h.decomp (φ ((famC K n l' ω').vec 1))
    obtain ⟨d, b, hY⟩ := h.decomp (φ ((famC K n l' ω').vec n))
    exact ⟨a, b, famC_transfer hn hp h hE φ hX hY⟩
  · rintro ⟨a, b, ha, hb, hl, hω⟩
    obtain ⟨l'', ω'', φ, hφ, h1, h2⟩ := normal_C_iso hn hp h.zinbiel
      (h.normalBasis_smul hn (by omega) ha hb hE1 hf)
    obtain ⟨-, -, h3, h4⟩ := famC_transfer hn hp h hE φ (sub_smul_mem_fst h1)
      (sub_smul_mem_snd h2)
    obtain rfl : l'' = l' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h3.trans hl.symm)
    obtain rfl : ω'' = ω' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h4.trans hω.symm)
    exact SuperIsomorphic.symm ⟨φ, hφ⟩

theorem famD_iso_iff_aux [CharZero K] (hn : 5 ≤ n) (hp : Even n) {l ω : K}
    (h : ExtData P n E f 0 l ω (n - 2))
    (hE : ∀ i j, 1 ≤ i → 1 ≤ j → E i * E j = (cNFs i j : K) • E (i + j))
    (hE1 : E 1 ∈ P 1) (hE3 : E (n - 2 - 1) ∈ P 1) (hf : f ∈ P 1) (l' ω' : K) :
    SuperIsomorphic P (famD K n l' ω').parity ↔
      ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧
        l' * a ^ (n - 1) = a ^ 2 * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (a * b * c * ω) ∧
        ω' * a ^ (n - 2) = b ^ 2 * ω := by
  constructor
  · intro hi
    obtain ⟨φ, -⟩ := hi.symm
    obtain ⟨a, r, hX⟩ := h.decomp (φ ((famD K n l' ω').vec 1))
    obtain ⟨d, b, hY⟩ := h.decomp (φ ((famD K n l' ω').vec n))
    exact ⟨a, b, r, famD_transfer hn hp h hE φ hX hY⟩
  · rintro ⟨a, b, c, ha, hb, hl, hω⟩
    have hn6 : 6 ≤ n := by rw [Nat.even_iff] at hp; omega
    have hN := h.normalBasis hn (by omega) (q := 1) (κ := -(b * c * ω) / a) (c := c) ha hb
      (by rw [div_mul_cancel₀ _ ha, neg_add_cancel])
      (add_mem (Submodule.smul_mem _ _ hE1) (Submodule.smul_mem _ _ hf))
      (add_mem (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hE3))
    obtain ⟨l'', ω'', φ, hφ, h1, h2⟩ := normal_D_iso hn hp h.zinbiel hN
    obtain ⟨-, -, h3, h4⟩ := famD_transfer hn hp h hE φ (a := a) (b := b) (r := c) (d := 0)
      (by rw [h1, sub_self]; exact Submodule.zero_mem _)
      (by
        rw [h2, zero_smul, zero_add, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (leftPow_anti (by omega) (by omega : 2 ≤ n - 2 - 1)
          (h.mem (by omega))))
    obtain rfl : l'' = l' := mul_right_cancel₀ (pow_ne_zero (n - 1) ha) (h3.trans hl.symm)
    obtain rfl : ω'' = ω' := mul_right_cancel₀ (pow_ne_zero (n - 2) ha) (h4.trans hω.symm)
    exact SuperIsomorphic.symm ⟨φ, hφ⟩

end Transfer

theorem famE_iso_iff' [CharZero K] (hn : 5 ≤ n) (α α' : K) :
    SuperIsomorphic (famE K n α).parity (famE K n α').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ α' * a ^ (n - 1) = b ^ 2 * α := by
  obtain ⟨E, f, h, hE, hEp, hf⟩ := famE_extData hn α
  exact famE_iso_iff_aux hn h hE hEp hf α'

theorem famA_iso_iff' [CharZero K] (hn : 5 ≤ n) (hp : Even n) (l l' : K) :
    SuperIsomorphic (famA K n l).parity (famA K n l').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l := by
  obtain ⟨E, f, h, -, hEp, hf⟩ := famA_extData hn hp l
  have hE1 := hEp 1 le_rfl (by omega)
  rw [Nat.cast_one] at hE1
  exact famA_iso_iff_aux hn hp h hE1 hf l'

theorem famB_iso_iff' [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (l ω l' ω' : K) :
    SuperIsomorphic (famB K n l ω).parity (famB K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a ^ 2 * b * l ∧
        ω' * a ^ (n - 1) = b ^ 2 * ω := by
  obtain ⟨E, f, h, hE, hEp, hf⟩ := famB_extData hn hp l ω
  have hE1 := hEp 1 le_rfl (by omega)
  rw [Nat.cast_one] at hE1
  exact famB_iso_iff_aux hn hp h hE hE1 hf l' ω'

theorem famC_iso_iff' [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (l ω l' ω' : K) :
    SuperIsomorphic (famC K n l ω).parity (famC K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' * a ^ (n - 1) = a * b * l ∧
        ω' * a ^ (n - 1) = b ^ 2 * ω := by
  obtain ⟨E, f, h, hE, hEp, hf⟩ := famC_extData hn hp l ω
  have hE1 := hEp 1 le_rfl (by omega)
  rw [Nat.cast_one] at hE1
  exact famC_iso_iff_aux hn hp h hE hE1 hf l' ω'

theorem famD_iso_iff' [CharZero K] (hn : 5 ≤ n) (hp : Even n) (l ω l' ω' : K) :
    SuperIsomorphic (famD K n l ω).parity (famD K n l' ω').parity ↔
      ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧
        l' * a ^ (n - 1) = a ^ 2 * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (a * b * c * ω) ∧
        ω' * a ^ (n - 2) = b ^ 2 * ω := by
  obtain ⟨E, f, h, hE, hEp, hf⟩ := famD_extData hn hp l ω
  have hE1 := hEp 1 le_rfl (by omega)
  have hE3 := hEp (n - 2 - 1) (by omega) (by omega)
  rw [Nat.cast_one] at hE1
  rw [natCast_zmod2_of_odd (by rw [Nat.even_iff] at hp; rw [Nat.odd_iff]; omega)] at hE3
  exact famD_iso_iff_aux hn hp h hE hE1 hE3 hf l' ω'

theorem eq_zpow_mul_iff {a : K} (ha : a ≠ 0) (k m : ℕ) (x y : K) :
    x = a ^ ((k : ℤ) - (m : ℤ)) * y ↔ x * a ^ m = a ^ k * y := by
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero m ha)]

/-- Proposition (fs:prop:iso), (A): `E_α ≅ E_α'` iff `α' = a² b^{-N} α`. -/
theorem famE_iso_iff [CharZero K] (hn : 5 ≤ n) (α α' : K) :
    SuperIsomorphic (famE K n α).parity (famE K n α').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ α' = a ^ 2 * b ^ (-((n - 1 : ℕ) : ℤ)) * α := by
  rw [famE_iso_iff' hn, exists_comm]
  refine exists_congr fun a => exists_congr fun b => ?_
  constructor
  · rintro ⟨hb, ha, h⟩
    refine ⟨ha, hb, ?_⟩
    have := (eq_zpow_mul_iff hb 0 (n - 1) α' (a ^ 2 * α)).2 (by rw [h, pow_zero, one_mul])
    rw [this, Nat.cast_zero, zero_sub]
    ring
  · rintro ⟨ha, hb, h⟩
    refine ⟨hb, ha, ?_⟩
    have := (eq_zpow_mul_iff hb 0 (n - 1) α' (a ^ 2 * α)).1
      (by rw [h, Nat.cast_zero, zero_sub]; ring)
    rw [this, pow_zero, one_mul]

/-- Proposition (fs:prop:iso), (B): `A_l ≅ A_l'` iff `l' = a^{1-N} b l`. -/
theorem famA_iso_iff [CharZero K] (hn : 5 ≤ n) (hp : Even n) (l l' : K) :
    SuperIsomorphic (famA K n l).parity (famA K n l').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' = a ^ (1 - ((n - 1 : ℕ) : ℤ)) * b * l := by
  rw [famA_iso_iff' hn hp]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun ha =>
    and_congr_right fun _ => ?_
  have := eq_zpow_mul_iff ha 1 (n - 1) l' (b * l)
  rw [Nat.cast_one, pow_one] at this
  rw [mul_assoc, ← this, mul_assoc]

/-- Proposition (fs:prop:iso), (C): `B_{l,ω} ≅ B_{l',ω'}` iff
`(l', ω') = (a^{2-N} b l, a^{-N} b² ω)`. -/
theorem famB_iso_iff [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (l ω l' ω' : K) :
    SuperIsomorphic (famB K n l ω).parity (famB K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' = a ^ (2 - ((n - 1 : ℕ) : ℤ)) * b * l ∧
        ω' = a ^ (-((n - 1 : ℕ) : ℤ)) * b ^ 2 * ω := by
  rw [famB_iso_iff' hn hp]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun ha =>
    and_congr_right fun _ => ?_
  have h1 := eq_zpow_mul_iff ha 2 (n - 1) l' (b * l)
  have h2 := eq_zpow_mul_iff ha 0 (n - 1) ω' (b ^ 2 * ω)
  rw [Nat.cast_ofNat] at h1
  rw [Nat.cast_zero, zero_sub, pow_zero, one_mul] at h2
  rw [mul_assoc, ← h1, ← h2, mul_assoc, mul_assoc]

/-- Proposition (fs:prop:iso), (D): `C_{l,ω} ≅ C_{l',ω'}` iff
`(l', ω') = (a^{1-N} b l, a^{-N} b² ω)`. -/
theorem famC_iso_iff [CharZero K] (hn : 5 ≤ n) (hp : Odd n) (l ω l' ω' : K) :
    SuperIsomorphic (famC K n l ω).parity (famC K n l' ω').parity ↔
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ l' = a ^ (1 - ((n - 1 : ℕ) : ℤ)) * b * l ∧
        ω' = a ^ (-((n - 1 : ℕ) : ℤ)) * b ^ 2 * ω := by
  rw [famC_iso_iff' hn hp]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun ha =>
    and_congr_right fun _ => ?_
  have h1 := eq_zpow_mul_iff ha 1 (n - 1) l' (b * l)
  have h2 := eq_zpow_mul_iff ha 0 (n - 1) ω' (b ^ 2 * ω)
  rw [Nat.cast_one, pow_one] at h1
  rw [Nat.cast_zero, zero_sub, pow_zero, one_mul] at h2
  rw [mul_assoc, ← h1, ← h2, mul_assoc, mul_assoc]

/-- Proposition (fs:prop:iso), (E): `D_{l,ω} ≅ D_{l',ω'}` iff
`l' = a^{2-N} b l - (N-1)/2 a^{1-N} b c ω` and `ω' = a^{1-N} b² ω`. -/
theorem famD_iso_iff [CharZero K] (hn : 5 ≤ n) (hp : Even n) (l ω l' ω' : K) :
    SuperIsomorphic (famD K n l ω).parity (famD K n l' ω').parity ↔
      ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧
        l' = a ^ (2 - ((n - 1 : ℕ) : ℤ)) * b * l -
          (((n - 1 : ℕ) : K) - 1) / 2 * a ^ (1 - ((n - 1 : ℕ) : ℤ)) * b * c * ω ∧
        ω' = a ^ (1 - ((n - 1 : ℕ) : ℤ)) * b ^ 2 * ω := by
  rw [famD_iso_iff' hn hp]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c =>
    and_congr_right fun ha => and_congr_right fun _ => and_congr ?_ ?_
  · have h1 := eq_zpow_mul_iff ha 1 (n - 1) l'
      (a * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (b * c * ω))
    rw [Nat.cast_one, pow_one] at h1
    have e1 : a ^ 2 * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (a * b * c * ω) =
        a * (a * b * l - (((n - 1 : ℕ) : K) - 1) / 2 * (b * c * ω)) := by ring
    have e2 : a ^ (2 - ((n - 1 : ℕ) : ℤ)) = a ^ (1 - ((n - 1 : ℕ) : ℤ)) * a := by
      rw [← zpow_add_one₀ ha]
      congr 1
      ring
    rw [e1, ← h1, e2]
    ring_nf
  · have h2 := eq_zpow_mul_iff ha 0 (n - 2) ω' (b ^ 2 * ω)
    rw [Nat.cast_zero, zero_sub, pow_zero, one_mul] at h2
    rw [← h2, show -((n - 2 : ℕ) : ℤ) = 1 - ((n - 1 : ℕ) : ℤ) by omega, mul_assoc]

theorem SuperIsomorphic.finrank_eq {A B : Type*} [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] {P : ZMod 2 → Submodule K A}
    {Q : ZMod 2 → Submodule K B} (h : SuperIsomorphic P Q) (i : ZMod 2) :
    finrank K (P i) = finrank K (Q i) := by
  obtain ⟨φ, hφ⟩ := h
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules (φ : A ≃ₗ[K] B) _ _ ?_)
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hφ i x).2 hx
  · intro hy
    exact ⟨φ.symm y, (hφ i _).1 (by rw [AlgEquiv.apply_symm_apply]; exact hy),
      AlgEquiv.apply_symm_apply φ y⟩

theorem eq_zero_iff_of_mul_eq {x y u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (h : x * u = v * y) :
    x = 0 ↔ y = 0 := by
  constructor
  · rintro rfl
    rw [zero_mul, eq_comm] at h
    exact (mul_eq_zero.1 h).resolve_left hv
  · rintro rfl
    rw [mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hu

theorem eq_of_mem_zero_one {x y : K} (hx : x ∈ ({0, 1} : Set K)) (hy : y ∈ ({0, 1} : Set K))
    (h : x = 0 ↔ y = 0) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Proposition (fs:prop:iso), (F): for even `n` superalgebras from different families are not
isomorphic. -/
theorem fam_disjoint_even (hn : 5 ≤ n) (hp : Even n) (α l l' ω' : K) :
    ¬ SuperIsomorphic (famE K n α).parity (famA K n l).parity ∧
      ¬ SuperIsomorphic (famE K n α).parity (famD K n l' ω').parity ∧
      ¬ SuperIsomorphic (famA K n l).parity (famD K n l' ω').parity := by
  have h1 := famE_finrank hn α
  have h2 := famA_finrank hn hp l
  have h3 := famD_finrank hn hp l' ω'
  rw [Nat.even_iff] at hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have := h.finrank_eq 0
    have := h.finrank_eq 1
    omega

/-- Proposition (fs:prop:iso), (F): for odd `n` superalgebras from different families are not
isomorphic. -/
theorem fam_disjoint_odd (hn : 5 ≤ n) (hp : Odd n) (α l ω l' ω' : K) :
    ¬ SuperIsomorphic (famE K n α).parity (famB K n l ω).parity ∧
      ¬ SuperIsomorphic (famE K n α).parity (famC K n l' ω').parity ∧
      ¬ SuperIsomorphic (famB K n l ω).parity (famC K n l' ω').parity := by
  have h1 := famE_finrank hn α
  have h2 := famB_finrank hn hp l ω
  have h3 := famC_finrank hn hp l' ω'
  rw [Nat.odd_iff] at hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have := h.finrank_eq 0
    have := h.finrank_eq 1
    omega

/-- Corollary (fs:cor:orbits), (A). -/
theorem famE_representatives [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n) (α : K) :
    ∃! β : K, β ∈ ({0, 1} : Set K) ∧
      SuperIsomorphic (famE K n α).parity (famE K n β).parity := by
  have huniq : ∀ β, SuperIsomorphic (famE K n α).parity (famE K n β).parity → (β = 0 ↔ α = 0) := by
    intro β h
    obtain ⟨a, b, ha, hb, e⟩ := (famE_iso_iff' hn α β).1 h
    exact eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (pow_ne_zero 2 hb) e
  have hex : ∃ β : K, β ∈ ({0, 1} : Set K) ∧
      SuperIsomorphic (famE K n α).parity (famE K n β).parity := by
    by_cases hα : α = 0
    · exact ⟨0, by simp, (famE_iso_iff' hn α 0).2 ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hα]⟩⟩
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq α⁻¹ (n := 2) (by omega)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact inv_ne_zero hα (by rw [← hz]; ring)
      exact ⟨1, by simp, (famE_iso_iff' hn α 1).2 ⟨1, z, one_ne_zero, hz0, by
        rw [hz, inv_mul_cancel₀ hα, one_pow, one_mul]⟩⟩
  obtain ⟨β, hβ, hi⟩ := hex
  refine ⟨β, ⟨hβ, hi⟩, fun γ hγ => ?_⟩
  have h1 := huniq β hi
  have h2 := huniq γ hγ.2
  exact eq_of_mem_zero_one hγ.1 hβ (h2.trans h1.symm)

/-- Corollary (fs:cor:orbits), (B), for `A^n_l`. -/
theorem famA_representatives [CharZero K] (hn : 5 ≤ n) (hp : Even n) (l : K) :
    ∃! l' : K, l' ∈ ({0, 1} : Set K) ∧
      SuperIsomorphic (famA K n l).parity (famA K n l').parity := by
  have huniq : ∀ β, SuperIsomorphic (famA K n l).parity (famA K n β).parity → (β = 0 ↔ l = 0) := by
    intro β h
    obtain ⟨a, b, ha, hb, e⟩ := (famA_iso_iff' hn hp l β).1 h
    exact eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero ha hb) e
  have hex : ∃ β : K, β ∈ ({0, 1} : Set K) ∧
      SuperIsomorphic (famA K n l).parity (famA K n β).parity := by
    by_cases hl : l = 0
    · exact ⟨0, by simp, (famA_iso_iff' hn hp l 0).2
        ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hl]⟩⟩
    · exact ⟨1, by simp, (famA_iso_iff' hn hp l 1).2 ⟨1, l⁻¹, one_ne_zero, inv_ne_zero hl, by
        rw [one_pow, one_mul, one_mul, inv_mul_cancel₀ hl]⟩⟩
  obtain ⟨β, hβ, hi⟩ := hex
  refine ⟨β, ⟨hβ, hi⟩, fun γ hγ => ?_⟩
  have h1 := huniq β hi
  have h2 := huniq γ hγ.2
  exact eq_of_mem_zero_one hγ.1 hβ (h2.trans h1.symm)

/-- Corollary (fs:cor:orbits), (B), for `D^n_{l,ω}`. -/
theorem famD_representatives [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n) (hp : Even n) (l ω : K) :
    ∃! p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famD K n l ω).parity (famD K n p.1 p.2).parity := by
  have huniq : ∀ p : K × K, SuperIsomorphic (famD K n l ω).parity (famD K n p.1 p.2).parity →
      (p.2 = 0 ↔ ω = 0) ∧ (ω = 0 → (p.1 = 0 ↔ l = 0)) := by
    intro p h
    obtain ⟨a, b, c, ha, hb, e1, e2⟩ := (famD_iso_iff' hn hp l ω p.1 p.2).1 h
    refine ⟨eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (pow_ne_zero 2 hb) e2, fun hω => ?_⟩
    rw [hω, mul_zero, mul_zero, sub_zero] at e1
    exact eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero (pow_ne_zero 2 ha) hb) e1
  have hex : ∃ p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famD K n l ω).parity (famD K n p.1 p.2).parity := by
    by_cases hω : ω = 0
    · by_cases hl : l = 0
      · exact ⟨(0, 0), by simp, (famD_iso_iff' hn hp l ω 0 0).2
          ⟨1, 1, 0, one_ne_zero, one_ne_zero, by simp [hl], by simp [hω]⟩⟩
      · exact ⟨(1, 0), by simp, (famD_iso_iff' hn hp l ω 1 0).2
          ⟨1, l⁻¹, 0, one_ne_zero, inv_ne_zero hl, by simp [hl], by simp [hω]⟩⟩
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω⁻¹ (n := 2) (by omega)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact inv_ne_zero hω (by rw [← hz]; ring)
      have hN : (((n - 1 : ℕ) : K) - 1) / 2 ≠ 0 := by
        refine div_ne_zero ?_ two_ne_zero
        rw [sub_ne_zero]
        exact_mod_cast (by omega : n - 1 ≠ 1)
      refine ⟨(0, 1), by simp, (famD_iso_iff' hn hp l ω 0 1).2
        ⟨1, z, l / ((((n - 1 : ℕ) : K) - 1) / 2 * ω), one_ne_zero, hz0, ?_, ?_⟩⟩
      · generalize (((n - 1 : ℕ) : K) - 1) / 2 = N at hN
        field_simp
        ring
      · rw [hz, inv_mul_cancel₀ hω, one_pow, one_mul]
  obtain ⟨p, hmem, hi⟩ := hex
  refine ⟨p, ⟨hmem, hi⟩, fun r hr => ?_⟩
  obtain ⟨h1, h1'⟩ := huniq p hi
  obtain ⟨h2, h2'⟩ := huniq r hr.2
  have hr1 := hr.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hmem
  rcases hmem with rfl | rfl | rfl <;> rcases hr1 with rfl | rfl | rfl <;>
    simp only [one_ne_zero, true_iff, false_iff] at h1 h1' h2 h2' ⊢ <;> simp_all

/-- Corollary (fs:cor:orbits), (C). -/
theorem famC_representatives [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    ∃! p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famC K n l ω).parity (famC K n p.1 p.2).parity := by
  have huniq : ∀ p : K × K, SuperIsomorphic (famC K n l ω).parity (famC K n p.1 p.2).parity →
      (p.1 = 0 ↔ l = 0) ∧ (p.2 = 0 ↔ ω = 0) := by
    intro p h
    obtain ⟨a, b, ha, hb, e1, e2⟩ := (famC_iso_iff' hn hp l ω p.1 p.2).1 h
    exact ⟨eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero ha hb) e1,
      eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (pow_ne_zero 2 hb) e2⟩
  have hex : ∃ p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famC K n l ω).parity (famC K n p.1 p.2).parity := by
    by_cases hω : ω = 0
    · by_cases hl : l = 0
      · exact ⟨(0, 0), by simp, (famC_iso_iff' hn hp l ω 0 0).2
          ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hl], by simp [hω]⟩⟩
      · exact ⟨(1, 0), by simp, (famC_iso_iff' hn hp l ω 1 0).2
          ⟨1, l⁻¹, one_ne_zero, inv_ne_zero hl, by simp [hl], by simp [hω]⟩⟩
    · by_cases hl : l = 0
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω⁻¹ (n := 2) (by omega)
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact inv_ne_zero hω (by rw [← hz]; ring)
        exact ⟨(0, 1), by simp, (famC_iso_iff' hn hp l ω 0 1).2
          ⟨1, z, one_ne_zero, hz0, by simp [hl], by simp [hz, hω]⟩⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ 2 / ω) (n := n - 3) (by omega)
        have hz0 : z ≠ 0 := by
          rintro rfl
          rw [zero_pow (by omega)] at hz
          exact div_ne_zero (pow_ne_zero 2 hl) hω hz.symm
        refine ⟨(1, 1), by simp, (famC_iso_iff' hn hp l ω 1 1).2
          ⟨z, z ^ (n - 2) / l, hz0, div_ne_zero (pow_ne_zero _ hz0) hl, ?_, ?_⟩⟩
        · rw [one_mul, mul_assoc, div_mul_cancel₀ _ hl, ← pow_succ']
          congr 1
          omega
        · have e : z ^ (n - 1) * (z ^ (n - 3) * ω) = (z ^ (n - 2)) ^ 2 * ω := by
            rw [← mul_assoc, ← pow_add, ← pow_mul]
            congr 2
            omega
          rw [hz, div_mul_cancel₀ _ hω] at e
          rw [one_mul, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hl), e]
  obtain ⟨p, hmem, hi⟩ := hex
  refine ⟨p, ⟨hmem, hi⟩, fun r hr => ?_⟩
  obtain ⟨h1, h1'⟩ := huniq p hi
  obtain ⟨h2, h2'⟩ := huniq r hr.2
  have hr1 := hr.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hmem
  refine Prod.ext (eq_of_mem_zero_one ?_ ?_ (h2.trans h1.symm))
    (eq_of_mem_zero_one ?_ ?_ (h2'.trans h1'.symm))
  · rcases hr1 with rfl | rfl | rfl | rfl <;> simp
  · rcases hmem with rfl | rfl | rfl | rfl <;> simp
  · rcases hr1 with rfl | rfl | rfl | rfl <;> simp
  · rcases hmem with rfl | rfl | rfl | rfl <;> simp

/-- Corollary (fs:cor:orbits), (D). -/
theorem famB_representatives [CharZero K] [IsAlgClosed K] (hn : 7 ≤ n) (hp : Odd n) (l ω : K) :
    ∃! p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famB K n l ω).parity (famB K n p.1 p.2).parity := by
  have hn5 : 5 ≤ n := by omega
  have huniq : ∀ p : K × K, SuperIsomorphic (famB K n l ω).parity (famB K n p.1 p.2).parity →
      (p.1 = 0 ↔ l = 0) ∧ (p.2 = 0 ↔ ω = 0) := by
    intro p h
    obtain ⟨a, b, ha, hb, e1, e2⟩ := (famB_iso_iff' hn5 hp l ω p.1 p.2).1 h
    exact ⟨eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero (pow_ne_zero 2 ha) hb) e1,
      eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (pow_ne_zero 2 hb) e2⟩
  have hex : ∃ p : K × K, p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K)) ∧
      SuperIsomorphic (famB K n l ω).parity (famB K n p.1 p.2).parity := by
    by_cases hω : ω = 0
    · by_cases hl : l = 0
      · exact ⟨(0, 0), by simp, (famB_iso_iff' hn5 hp l ω 0 0).2
          ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hl], by simp [hω]⟩⟩
      · exact ⟨(1, 0), by simp, (famB_iso_iff' hn5 hp l ω 1 0).2
          ⟨1, l⁻¹, one_ne_zero, inv_ne_zero hl, by simp [hl], by simp [hω]⟩⟩
    · by_cases hl : l = 0
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω⁻¹ (n := 2) (by omega)
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact inv_ne_zero hω (by rw [← hz]; ring)
        exact ⟨(0, 1), by simp, (famB_iso_iff' hn5 hp l ω 0 1).2
          ⟨1, z, one_ne_zero, hz0, by simp [hl], by simp [hz, hω]⟩⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ 2 / ω) (n := n - 5) (by omega)
        have hz0 : z ≠ 0 := by
          rintro rfl
          rw [zero_pow (by omega)] at hz
          exact div_ne_zero (pow_ne_zero 2 hl) hω hz.symm
        refine ⟨(1, 1), by simp, (famB_iso_iff' hn5 hp l ω 1 1).2
          ⟨z, z ^ (n - 3) / l, hz0, div_ne_zero (pow_ne_zero _ hz0) hl, ?_, ?_⟩⟩
        · rw [one_mul, mul_assoc, div_mul_cancel₀ _ hl, ← pow_add]
          congr 1
          omega
        · have e : z ^ (n - 1) * (z ^ (n - 5) * ω) = (z ^ (n - 3)) ^ 2 * ω := by
            rw [← mul_assoc, ← pow_add, ← pow_mul]
            congr 2
            omega
          rw [hz, div_mul_cancel₀ _ hω] at e
          rw [one_mul, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hl), e]
  obtain ⟨p, hmem, hi⟩ := hex
  refine ⟨p, ⟨hmem, hi⟩, fun r hr => ?_⟩
  obtain ⟨h1, h1'⟩ := huniq p hi
  obtain ⟨h2, h2'⟩ := huniq r hr.2
  have hr1 := hr.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hmem
  refine Prod.ext (eq_of_mem_zero_one ?_ ?_ (h2.trans h1.symm))
    (eq_of_mem_zero_one ?_ ?_ (h2'.trans h1'.symm))
  · rcases hr1 with rfl | rfl | rfl | rfl <;> simp
  · rcases hmem with rfl | rfl | rfl | rfl <;> simp
  · rcases hr1 with rfl | rfl | rfl | rfl <;> simp
  · rcases hmem with rfl | rfl | rfl | rfl <;> simp

/-- Corollary (fs:cor:orbits), (E): `α = ω / l²` if `l ≠ 0`. -/
theorem famB_five_parameter [CharZero K] {l : K} (hl : l ≠ 0) (ω α : K) :
    SuperIsomorphic (famB K 5 l ω).parity (famB K 5 1 α).parity ↔ α = ω / l ^ 2 := by
  have h5 : Odd 5 := by decide
  rw [famB_iso_iff' le_rfl h5]
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2⟩
    have e1 : a ^ 2 = b * l := by
      refine mul_left_cancel₀ (pow_ne_zero 2 ha) ?_
      linear_combination h1
    have e2 : b ^ 2 * (α * l ^ 2) = b ^ 2 * ω := by
      rw [← h2]
      linear_combination (-(α * (a ^ 2 + b * l))) * e1
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) e2
  · rintro rfl
    refine ⟨1, l⁻¹, one_ne_zero, inv_ne_zero hl, ?_, ?_⟩
    · rw [one_pow, one_mul, one_pow, one_mul, inv_mul_cancel₀ hl]
    · rw [one_pow, mul_one, inv_pow, div_eq_inv_mul]

/-- Corollary (fs:cor:orbits), (E): the case `n = 5`. -/
theorem famB_five_representatives [CharZero K] [IsAlgClosed K] (l ω : K) :
    ∃! p : K × K, p ∈ ({(0, 0), (0, 1)} ∪ Set.range fun α : K => ((1 : K), α) : Set (K × K)) ∧
      SuperIsomorphic (famB K 5 l ω).parity (famB K 5 p.1 p.2).parity := by
  have h5 : Odd 5 := by decide
  by_cases hl : l = 0
  · have huniq : ∀ p : K × K, SuperIsomorphic (famB K 5 l ω).parity (famB K 5 p.1 p.2).parity →
        p.1 = 0 ∧ (p.2 = 0 ↔ ω = 0) := by
      intro p h
      obtain ⟨a, b, ha, hb, e1, e2⟩ := (famB_iso_iff' le_rfl h5 l ω p.1 p.2).1 h
      exact ⟨(eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero (pow_ne_zero 2 ha) hb) e1).2 hl,
        eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (pow_ne_zero 2 hb) e2⟩
    have hex : ∃ α : K, α ∈ ({0, 1} : Set K) ∧
        SuperIsomorphic (famB K 5 l ω).parity (famB K 5 0 α).parity := by
      by_cases hω : ω = 0
      · exact ⟨0, by simp, (famB_iso_iff' le_rfl h5 l ω 0 0).2
          ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hl], by simp [hω]⟩⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω⁻¹ (n := 2) (by omega)
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact inv_ne_zero hω (by rw [← hz]; ring)
        exact ⟨1, by simp, (famB_iso_iff' le_rfl h5 l ω 0 1).2
          ⟨1, z, one_ne_zero, hz0, by simp [hl], by simp [hz, hω]⟩⟩
    obtain ⟨α, hα, hi⟩ := hex
    refine ⟨(0, α), ⟨Or.inl (by rcases hα with rfl | rfl <;> simp), hi⟩, fun r hr => ?_⟩
    obtain ⟨-, h1⟩ := huniq (0, α) hi
    obtain ⟨h2, h2'⟩ := huniq r hr.2
    refine Prod.ext h2 (eq_of_mem_zero_one ?_ hα (h2'.trans h1.symm))
    rcases hr.1 with h3 | ⟨β, rfl⟩
    · rcases h3 with rfl | rfl <;> simp
    · exact absurd h2 one_ne_zero
  · refine ⟨(1, ω / l ^ 2), ⟨Or.inr ⟨_, rfl⟩, (famB_five_parameter hl ω _).2 rfl⟩, fun r hr => ?_⟩
    obtain ⟨a, b, ha, hb, e1, -⟩ := (famB_iso_iff' le_rfl h5 l ω r.1 r.2).1 hr.2
    have h1 : r.1 ≠ 0 := fun h => hl
      ((eq_zero_iff_of_mul_eq (pow_ne_zero _ ha) (mul_ne_zero (pow_ne_zero 2 ha) hb) e1).1 h)
    rcases hr.1 with h3 | ⟨β, rfl⟩
    · exact absurd (by rcases h3 with rfl | rfl <;> rfl) h1
    · exact Prod.ext rfl ((famB_five_parameter hl ω β).1 hr.2)

end ZinbielGradings
