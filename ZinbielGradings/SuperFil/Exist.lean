import ZinbielGradings.SuperNull

/-!
# The filiform Zinbiel superalgebras `E`, `A`, `B`, `C`, `D` (Section 5.1)

The superalgebras of (fs:def:list) are filiform Zinbiel superalgebras with a nonzero odd part
(fs:lem:exist).  The definitions `famE`, …, `famD` are in `ZinbielGradings.Tables`.
-/

open Module

namespace ZinbielGradings

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Extensions of `NF^s_{n-1}` and `NF_{n-1}` -/

/-- `dim Z_p` is the number of basis vectors of parity `p`. -/
theorem Table.finrank_parity (T : Table K n) (p : ZMod 2) :
    finrank K (T.parity p) = ∑ i : Fin n, if T.par i = p then 1 else 0 := by
  have hli : LinearIndependent K (fun i : ({i | T.par i = p} : Set (Fin n)) => T.e i) :=
    T.e.linearIndependent.comp _ Subtype.val_injective
  rw [Table.parity_eq_span, Set.image_eq_range, finrank_span_eq_card hli, ← Finset.card_filter,
    Fintype.card_subtype]
  rfl

theorem Table.vec_mem_parity (T : Table K n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    T.vec k ∈ T.parity (T.par ⟨k - 1, by omega⟩) := by
  rw [T.vec_eq_e hk hkn, T.parity_eq_span]
  exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem Table.vec_ne_zero (T : Table K n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : T.vec k ≠ 0 := by
  rw [T.vec_eq_e hk hkn]
  exact T.e.ne_zero _

/-- The sign and the constants `c(i, j)` in the Zinbiel superidentity. -/
theorem cNFs_superid_smul {i j k : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (cNFs i j : K) * (cNFs (i + j) k : K) = (cNFs j k : K) * (cNFs i (j + k) : K) +
      (koszulSign (j : ZMod 2) (k : ZMod 2) : K) * ((cNFs k j : K) * (cNFs i (k + j) : K)) := by
  rw [add_comm k j]
  by_cases hjk : j % 2 = 1 ∧ k % 2 = 1
  · obtain ⟨h1, h2⟩ := cNFs_superid_odd hi hjk.1 hjk.2
    have hs : koszulSign (j : ZMod 2) (k : ZMod 2) = -1 := by
      simp [koszulSign, zmod2_natCast_eq_one, hjk]
    rw [hs, h1, ← Nat.cast_mul, h2]
    simp
  · have hs : koszulSign (j : ZMod 2) (k : ZMod 2) = 1 := by
      simp only [koszulSign, zmod2_natCast_eq_one]
      exact ite_eq_right hjk
    have := congrArg (Nat.cast : ℕ → K) (cNFs_superid hi hj hk hjk)
    push_cast at this
    rw [hs, this]
    push_cast
    ring

/-- The parity of the basis vectors of an extended algebra. -/
theorem ext_vec_mem_parity (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (extTable K n c p q l₁ l₂ ω s).vec k ∈ (extTable K n c p q l₁ l₂ ω s).parity (p k) := by
  have := (extTable K n c p q l₁ l₂ ω s).vec_mem_parity hk hkn.le
  have e : (extTable K n c p q l₁ l₂ ω s).par ⟨k - 1, by omega⟩ = p k := by
    simp only [extTable, Table.ofNat, show k - 1 + 1 = k by omega, hkn.ne, ite_false]
  rwa [e] at this

theorem ext_last_mem_parity (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    (hn : 1 ≤ n) :
    (extTable K n c p q l₁ l₂ ω s).vec n ∈ (extTable K n c p q l₁ l₂ ω s).parity q := by
  have := (extTable K n c p q l₁ l₂ ω s).vec_mem_parity hn le_rfl
  have e : (extTable K n c p q l₁ l₂ ω s).par ⟨n - 1, by omega⟩ = q := by
    simp only [extTable, Table.ofNat, show n - 1 + 1 = n by omega, ite_true]
  rwa [e] at this

/-- The products of an extended algebra respect the parity. -/
theorem ext_isSuperalgebra (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    (hn : 4 ≤ n) (hsn : s < n) (hp : ∀ i j, p (i + j) = p i + p j)
    (h₁ : l₁ ≠ 0 → p (n - 1) = q + p 1) (h₂ : l₂ ≠ 0 → p (n - 1) = q + p 2)
    (h₃ : ω ≠ 0 → p s = q + q) : IsSuperalgebra (extTable K n c p q l₁ l₂ ω s).parity := by
  refine Table.isSuperalgebra_parity _ fun i j k h => ?_
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [extTable, Table.ofNat, extCoeff, chainCoeff] at h ⊢
  split_ifs at h with a1 a2 a3 a4 a5 <;> try exact absurd rfl h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ← a2.1, hp]
  · rw [ite_eq_right (by omega), ite_eq_left a3.1, ite_eq_right (by omega), a3.2.1, a3.2.2, h₁ h]
  · rw [ite_eq_right (by omega), ite_eq_left a4.1, ite_eq_right (by omega), a4.2.1, a4.2.2, h₂ h]
  · rw [ite_eq_right (by omega), ite_eq_left a5.1, ite_eq_left a5.2.1, a5.2.2, h₃ h]

/-- The identity (g:eq:superid) for the extensions of `NF^s_{n-1}` used in `A`, `B`, `C`, `D`. -/
theorem extNFs_isZinbielSuperalgebra (hn : 5 ≤ n) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    (h₁ : l₁ ≠ 0 → ((n - 1 : ℕ) : ZMod 2) = q + 1) (h₂ : l₂ ≠ 0 → ((n - 1 : ℕ) : ZMod 2) = q)
    (h₃ : ω ≠ 0 → (s : ZMod 2) = 0)
    (hs : s = n - 1 ∨ (s = n - 2 ∧ q = 1 ∧ Even n)) :
    IsZinbielSuperalgebra (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity := by
  set T := extTable K n cNFs (fun i => i) q l₁ l₂ ω s with hT
  have hqq : q + q = 0 := CharTwo.add_self_eq_zero q
  have hS : IsSuperalgebra T.parity := by
    refine ext_isSuperalgebra _ _ _ _ _ _ _ (by omega) (by omega) (fun i j => Nat.cast_add i j)
      (fun h => by rw [h₁ h]; simp) (fun h => ?_) (fun h => by rw [h₃ h, hqq])
    rw [h₂ h]
    have : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, add_zero]
  let W : ℕ → T.Alg := fun m => if m < n then T.vec m else 0
  have core : ∀ {i j}, 1 ≤ i → i < n → 1 ≤ j → j < n →
      T.vec i * T.vec j = (cNFs i j : K) • W (i + j) := by
    intro i j hi hin hj hjn
    by_cases h : i + j < n
    · simp only [W, h, ite_true]; exact ext_mul _ _ _ _ _ _ _ hi hj h
    · simp only [W, h, ite_false, smul_zero]
      exact ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega)
  have WR : ∀ {m k}, 1 ≤ m → 1 ≤ k → k < n → W m * T.vec k = (cNFs m k : K) • W (m + k) := by
    intro m k hm hk hkn
    by_cases h : m < n
    · rw [← core hm h hk hkn]; simp only [W, h, ite_true]
    · have h' : ¬ m + k < n := by omega
      simp only [W, h, h', ite_false, zero_mul, smul_zero]
  have WL : ∀ {i m}, 1 ≤ i → i < n → 1 ≤ m → T.vec i * W m = (cNFs i m : K) • W (i + m) := by
    intro i m hi hin hm
    by_cases h : m < n
    · rw [← core hi hin hm h]; simp only [W, h, ite_true]
    · have h' : ¬ i + m < n := by omega
      simp only [W, h, h', ite_false, mul_zero, smul_zero]
  have vf : ∀ {i}, i < n → T.vec i * T.vec n = 0 := fun h => ext_mul_last _ _ _ _ _ _ _ h
  have fv3 : ∀ {j}, 3 ≤ j → j < n → T.vec n * T.vec j = 0 := fun h h' =>
    ext_last_mul _ _ _ _ _ _ _ h h'
  have fv : ∀ {j}, 1 ≤ j → j < n → ∃ a : K, T.vec n * T.vec j = a • T.vec (n - 1) := by
    intro j hj hjn
    obtain rfl | rfl | h : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
    · exact ⟨l₁, ext_last_mul_one _ _ _ _ _ _ _ (by omega)⟩
    · exact ⟨l₂, ext_last_mul_two _ _ _ _ _ _ _ (by omega)⟩
    · exact ⟨0, by rw [fv3 h hjn, zero_smul]⟩
  have ff : T.vec n * T.vec n = ω • T.vec s := ext_last_mul_last _ _ _ _ _ _ _ (by omega)
  have vN : ∀ {i}, 1 ≤ i → i ≤ n → T.vec i * T.vec (n - 1) = 0 := by
    intro i hi hin
    rcases hin.lt_or_eq with hin | rfl
    · exact ext_mul_eq_zero _ _ _ _ _ _ _ hin (by omega) (by omega)
    · exact fv3 (by omega) (by omega)
  have Nv : ∀ {i}, 1 ≤ i → i ≤ n → T.vec (n - 1) * T.vec i = 0 := by
    intro i hi hin
    rcases hin.lt_or_eq with hin | rfl
    · exact ext_mul_eq_zero _ _ _ _ _ _ _ (by omega) hin (by omega)
    · exact vf (by omega)
  have fW : ∀ {m}, 3 ≤ m → T.vec n * W m = 0 := by
    intro m hm
    by_cases h : m < n
    · simp only [W, h, ite_true]; exact fv3 hm h
    · simp only [W, h, ite_false, mul_zero]
  have Wf : ∀ {m}, W m * T.vec n = 0 := by
    intro m
    by_cases h : m < n
    · simp only [W, h, ite_true]; exact vf h
    · simp only [W, h, ite_false, zero_mul]
  -- the element `w = e_n e_n`
  have sv : ∀ {i}, 1 ≤ i → i ≤ n → T.vec s * T.vec i = 0 := by
    intro i hi hin
    rcases hs with rfl | ⟨rfl, -, hev⟩
    · exact Nv hi hin
    · rcases hin.lt_or_eq with hin | rfl
      · rcases hi.eq_or_lt with rfl | hi
        · have hc : cNFs (n - 2) 1 = 0 := by
            obtain ⟨m, hm⟩ := hev
            rw [show n - 2 = 2 * (m - 1) by omega]
            exact cNFs_even_odd (m - 1) 0 (by omega)
          rw [core (by omega) (by omega) le_rfl (by omega), hc, Nat.cast_zero, zero_smul]
        · exact ext_mul_eq_zero _ _ _ _ _ _ _ (by omega) hin (by omega)
      · exact vf (by omega)
  have fs : T.vec n * T.vec s = 0 := fv3 (by omega) (by omega)
  have par_lt : ∀ i : Fin n, (i : ℕ) + 1 < n → T.par i = (((i : ℕ) + 1 : ℕ) : ZMod 2) := by
    intro i hi
    simp only [hT, extTable, Table.ofNat, hi.ne, ite_false]
  have par_n : ∀ i : Fin n, (i : ℕ) + 1 = n → T.par i = q := by
    intro i hi
    simp only [hT, extTable, Table.ofNat, hi, ite_true]
  refine isZinbielSuperalgebra_of_basis hS T.e T.par (fun i => ?_) fun i j k => ?_
  · rw [T.parity_eq_span]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  rw [← T.vec_succ, ← T.vec_succ, ← T.vec_succ]
  rcases (show (i : ℕ) + 1 ≤ n by omega).lt_or_eq with hi' | hi' <;>
    rcases (show (j : ℕ) + 1 ≤ n by omega).lt_or_eq with hj' | hj' <;>
    rcases (show (k : ℕ) + 1 ≤ n by omega).lt_or_eq with hk' | hk'
  · rw [par_lt j hj', par_lt k hk', core (by omega) hi' (by omega) hj',
      core (by omega) hj' (by omega) hk', core (by omega) hk' (by omega) hj', smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, WR (by omega) (by omega) hk', WL (by omega) hi' (by omega),
      WL (by omega) hi' (by omega), ← Int.cast_smul_eq_zsmul K,
      add_comm ((k : ℕ) + 1) ((j : ℕ) + 1), add_assoc ((i : ℕ) + 1) ((j : ℕ) + 1) ((k : ℕ) + 1),
      smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    have := cNFs_superid_smul (K := K) (i := i + 1) (j := j + 1) (k := k + 1) (by omega)
      (by omega) (by omega)
    rw [add_comm ((k : ℕ) + 1) ((j : ℕ) + 1), ← mul_assoc] at this
    exact this
  · obtain ⟨a, ha⟩ := fv (j := j + 1) (by omega) hj'
    rw [hk', core (by omega) hi' (by omega) hj', smul_mul_assoc, Wf, vf hj', ha, mul_smul_comm,
      vN (by omega) hi'.le]
    simp
  · obtain ⟨a, ha⟩ := fv (j := k + 1) (by omega) hk'
    rw [hj', vf hi', vf hk', ha, mul_smul_comm, vN (by omega) hi'.le]
    simp
  · rw [hj', hk', vf hi', ff, mul_smul_comm, par_n j hj', par_n k hk']
    rcases hs with rfl | ⟨-, rfl, -⟩
    · rw [vN (by omega) hi'.le]
      simp
    · have : koszulSign 1 1 = -1 := by decide
      rw [this]
      simp
  · obtain ⟨a, ha⟩ := fv (j := j + 1) (by omega) hj'
    rw [hi', ha, core (by omega) hj' (by omega) hk', core (by omega) hk' (by omega) hj',
      smul_mul_assoc, Nv (by omega) hk'.le, mul_smul_comm, mul_smul_comm]
    by_cases h : (j : ℕ) + 1 + (k + 1) = 2
    · have e1 : (j : ℕ) = 0 := by omega
      have e2 : (k : ℕ) = 0 := by omega
      have : koszulSign 1 1 = -1 := by decide
      rw [par_lt j hj', par_lt k hk', e1, e2]
      simp [this]
    · rw [fW (by omega), fW (by omega)]
      simp
  · obtain ⟨a, ha⟩ := fv (j := j + 1) (by omega) hj'
    rw [hi', hk', ha, vf hj', smul_mul_assoc, mul_smul_comm, Nv (by omega) le_rfl,
      vN (by omega) le_rfl]
    simp
  · obtain ⟨a, ha⟩ := fv (j := k + 1) (by omega) hk'
    rw [hi', hj', ff, ha, vf hk', smul_mul_assoc, mul_smul_comm, sv (by omega) hk'.le,
      vN (by omega) le_rfl]
    simp
  · rw [hi', hj', hk', ff, smul_mul_assoc, mul_smul_comm, sv (by omega) le_rfl, fs]
    simp

/-- An isomorphism from an extension of `NF^s_{n-1}` or `NF_{n-1}` onto `(A, P)`: it is enough to
have elements `E_1, …, E_{n-1}, F` spanning `A` with the same multiplication table. -/
theorem ext_superIso {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] {P : ZMod 2 → Submodule K A} (hP : IsSuperalgebra P) (hn : 4 ≤ n)
    (hA : finrank K A = n) (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n) (hT : IsSuperalgebra (extTable K n c p q l₁ l₂ ω s).parity)
    (E : ℕ → A) (F : A) (h0 : ∀ k, n ≤ k → E k = 0)
    (hspan : ⊤ ≤ Submodule.span K (insert F (E '' Set.Icc 1 (n - 1))))
    (hE : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → E i * E j = (c i j : K) • E (i + j))
    (hEF : ∀ i, 1 ≤ i → i < n → E i * F = 0) (hF1 : F * E 1 = l₁ • E (n - 1))
    (hF2 : F * E 2 = l₂ • E (n - 1)) (hF3 : ∀ k, 3 ≤ k → k < n → F * E k = 0)
    (hFF : F * F = ω • E s) (hEp : ∀ i, 1 ≤ i → i < n → E i ∈ P (p i)) (hFp : F ∈ P q) :
    ∃ φ : (extTable K n c p q l₁ l₂ ω s).Alg ≃ₐ[K] A,
      (∀ i x, φ x ∈ P i ↔ x ∈ (extTable K n c p q l₁ l₂ ω s).parity i) ∧
      (∀ k, 1 ≤ k → k < n → φ ((extTable K n c p q l₁ l₂ ω s).vec k) = E k) ∧
      φ ((extTable K n c p q l₁ l₂ ω s).vec n) = F := by
  set T := extTable K n c p q l₁ l₂ ω s with hTdef
  let G : ℕ → A := fun k => if k = n then F else E k
  have Glt : ∀ {k}, k ≠ n → G k = E k := fun h => ite_eq_right h
  have Gn : G n = F := ite_eq_left rfl
  let b : Fin n → A := fun i => G ((i : ℕ) + 1)
  have htop : ⊤ ≤ Submodule.span K (Set.range b) := by
    refine hspan.trans (Submodule.span_mono ?_)
    rintro _ (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨⟨n - 1, by omega⟩, by simp only [b, show n - 1 + 1 = n by omega]; exact Gn⟩
    · have := hk.1
      have := hk.2
      exact ⟨⟨k - 1, by omega⟩, by
        simp only [b, show k - 1 + 1 = k by omega]; exact Glt (by omega)⟩
  let e' := basisOfTopLeSpanOfCardEqFinrank b htop (by rw [Fintype.card_fin, hA])
  have he' : ∀ i, e' i = b i := fun i => by simp [e']
  have hr : ∀ k, 1 ≤ k → k < n → e'.repr (E k) = T.e.repr (T.vec k) := by
    intro k hk hkn
    rw [T.vec_eq_e hk hkn.le, show E k = e' ⟨k - 1, by omega⟩ by
      rw [he']; simp only [b, show k - 1 + 1 = k by omega]; exact (Glt hkn.ne).symm,
      Basis.repr_self, Basis.repr_self]
  have hmul : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      e'.repr (G i * G j) = T.e.repr (T.vec i * T.vec j) := by
    intro i j hi hin hj hjn
    rcases hin.lt_or_eq with hin | rfl <;> rcases hjn.lt_or_eq with hjn | rfl
    · rw [Glt hin.ne, Glt hjn.ne, hE i j hi hin hj hjn]
      by_cases h : i + j < n
      · rw [hTdef, ext_mul _ _ _ _ _ _ _ hi hj h, map_smul, map_smul, hr _ (by omega) h]
      · rw [hTdef, ext_mul_eq_zero _ _ _ _ _ _ _ hin hjn (by omega), h0 _ (by omega), smul_zero,
          map_zero, map_zero]
    · rw [Glt hin.ne, Gn, hEF i hi hin, hTdef, ext_mul_last _ _ _ _ _ _ _ hin, map_zero, map_zero]
    · rw [Glt hjn.ne, Gn]
      obtain rfl | rfl | h : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
      · rw [hF1, hTdef, ext_last_mul_one _ _ _ _ _ _ _ hn, map_smul, map_smul,
          hr _ (by omega) (by omega)]
      · rw [hF2, hTdef, ext_last_mul_two _ _ _ _ _ _ _ hn, map_smul, map_smul,
          hr _ (by omega) (by omega)]
      · rw [hF3 j h hjn, hTdef, ext_last_mul _ _ _ _ _ _ _ h hjn, map_zero, map_zero]
    · rw [Gn, hFF, hTdef, ext_last_mul_last _ _ _ _ _ _ _ hn, map_smul, map_smul, hr _ hs hsn]
  obtain ⟨φ, hφP, hφ⟩ := exists_superIso_of_same_table hT hP T.e e' (fun i j k => by
      have hi := i.isLt
      have hj := j.isLt
      rw [he', he', ← T.vec_succ, ← T.vec_succ]
      exact DFunLike.congr_fun (hmul _ _ (by omega) (by omega) (by omega) (by omega)) k)
    T.par (fun i => by
      rw [T.parity_eq_span]
      exact Submodule.subset_span ⟨i, rfl, rfl⟩) (fun i => by
      have hi := i.isLt
      rw [he']
      by_cases h : (i : ℕ) + 1 = n
      · simp only [b, hTdef, extTable, Table.ofNat, h, ite_true]
        rw [Gn]
        exact hFp
      · simp only [b, hTdef, extTable, Table.ofNat, h, ite_false]
        rw [Glt h]
        exact hEp _ (by omega) (by omega))
  have hv : ∀ k, 1 ≤ k → k ≤ n → φ (T.vec k) = G k := by
    intro k hk hkn
    rw [T.vec_eq_e hk hkn, hφ, he']
    simp only [b, show k - 1 + 1 = k by omega]
  exact ⟨φ, hφP, fun k hk hkn => (hv k hk hkn.le).trans (Glt hkn.ne),
    (hv n (by omega) le_rfl).trans Gn⟩

/-! ### Products in `NF^s_N` -/

/-- The element `e_i ⋆ e_j = e_i e_j + (-1)^{|e_i||e_j|} e_j e_i` of `NF^s_N`. -/
def NFs.star (K : Type*) [Field K] (N i j : ℕ) : (NFs K N).Alg :=
  (NFs K N).vec i * (NFs K N).vec j +
    koszulSign (i : ZMod 2) (j : ZMod 2) • ((NFs K N).vec j * (NFs K N).vec i)

theorem NFs.star_eq (N : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    NFs.star K N i j = ((cNFs i j : K) + (koszulSign (i : ZMod 2) (j : ZMod 2) : K) *
      (cNFs j i : K)) • (NFs K N).vec (i + j) := by
  rw [NFs.star, NFs_mul K N hi hj, NFs_mul K N hj hi, ← Int.cast_smul_eq_zsmul K, smul_smul,
    add_comm j i, ← add_smul]

/-- Formulas (fs:eq:nfsfacts): `e_k e_1`. -/
theorem NFs.vec_mul_one (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (NFs K N).vec k * (NFs K N).vec 1 = if k % 2 = 1 then (NFs K N).vec (k + 1) else 0 := by
  rw [NFs_mul K N hk le_rfl]
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have := cNFs_odd_odd m 0
    simp only [mul_zero, zero_add, add_zero, Nat.choose_zero_right] at this
    rw [this, Nat.cast_one, one_smul]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have := cNFs_even_odd m 0 (by omega)
    simp only [mul_zero, zero_add] at this
    rw [this, Nat.cast_zero, zero_smul]

theorem cNFs_one_right {k : ℕ} (hk : 1 ≤ k) : cNFs k 1 = if k % 2 = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have := cNFs_odd_odd m 0
    simpa using this
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have := cNFs_even_odd m 0 (by omega)
    simpa using this

/-- Formulas (fs:eq:nfsfacts): `e_1 ⋆ e_j`. -/
theorem NFs.star_one (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    NFs.star K N 1 j = if j % 2 = 0 then (NFs K N).vec (j + 1) else 0 := by
  rw [NFs.star_eq N le_rfl hj, cNFs_one, cNFs_one_right hj, add_comm 1 j]
  by_cases h : j % 2 = 1
  · have : koszulSign ((1 : ℕ) : ZMod 2) (j : ZMod 2) = -1 := by
      simp [koszulSign, zmod2_natCast_eq_one, h]
    rw [this, ite_eq_left h, ite_eq_right (by omega)]
    simp
  · simp [h]

/-- The constants `c(2, j)`, `c(j, 2)`. -/
theorem cNFs_two {j : ℕ} (hj : 1 ≤ j) : cNFs 2 j + cNFs j 2 = j / 2 + 1 := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have h1 := cNFs_even_even 1 m le_rfl (by omega)
    have h2 := cNFs_even_even m 1 (by omega) le_rfl
    rw [mul_one] at h1 h2
    rw [h1, h2, show 1 + m - 1 = m by omega, show m + 1 - 1 = m by omega, Nat.choose_self,
      Nat.choose_one_right]
    omega
  · have h1 := cNFs_even_odd 1 m le_rfl
    have h2 := cNFs_odd_even' m 1 le_rfl
    rw [mul_one] at h1 h2
    rw [h1, h2, Nat.choose_one_right]
    omega

/-- Formulas (fs:eq:nfsfacts): `e_2 ⋆ e_j = (⌊j/2⌋ + 1) e_{j+2}`. -/
theorem NFs.star_two (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    NFs.star K N 2 j = ((j / 2 + 1 : ℕ) : K) • (NFs K N).vec (j + 2) := by
  have h0 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have : koszulSign ((2 : ℕ) : ZMod 2) (j : ZMod 2) = 1 := by
    rw [h0]
    exact ite_eq_right fun h => absurd h.1 (by decide)
  rw [NFs.star_eq N (by omega) hj, this, Int.cast_one, one_mul, ← Nat.cast_add, cNFs_two hj,
    add_comm 2 j]

/-- Formula (fs:eq:starspan): the elements `e_i ⋆ e_j` span `⟨e_3, …, e_N⟩`. -/
theorem NFs.span_star [CharZero K] (N : ℕ) :
    Submodule.span K {z | ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ z = NFs.star K N i j} =
      Submodule.span K ((NFs K N).vec '' Set.Icc 3 N) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    by_cases h2 : i + j = 2
    · obtain rfl : i = 1 := by omega
      obtain rfl : j = 1 := by omega
      rw [NFs.star_one N le_rfl]
      exact Submodule.zero_mem _
    · rw [NFs.star_eq N hi hj]
      refine Submodule.smul_mem _ _ ?_
      by_cases hN : i + j ≤ N
      · exact Submodule.subset_span ⟨_, ⟨by omega, hN⟩, rfl⟩
      · rw [(NFs K N).vec_eq_zero (Or.inr (by omega))]
        exact Submodule.zero_mem _
  · rintro _ ⟨k, ⟨hk, -⟩, rfl⟩
    rcases hk.eq_or_lt with rfl | hk
    · refine Submodule.subset_span ⟨1, 2, le_rfl, by omega, ?_⟩
      rw [NFs.star_one N (by omega)]
      rfl
    · have h := NFs.star_two (K := K) N (j := k - 2) (by omega)
      rw [show k - 2 + 2 = k by omega] at h
      have hc : (((k - 2) / 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [SetLike.mem_coe, ← inv_smul_smul₀ hc ((NFs K N).vec k), ← h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, k - 2, by omega, by omega, rfl⟩)

/-- In `NF_N` we have `e_k e_1 = k e_{k+1}`. -/
theorem NF.vec_mul_one (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (NF K N).vec k * (NF K N).vec 1 = (k : K) • (NF K N).vec (k + 1) := by
  rw [NF_mul K N hk le_rfl, show k + 1 - 1 = k by omega, Nat.choose_one_right]

/-! ### The families -/

theorem cNFs_one' (j : ℕ) (_ : 1 ≤ j) : cNFs 1 j = 1 := cNFs_one j

/-- The dimensions of the parts of an extension of `NF^s_{n-1}`. -/
theorem extNFs_finrank (hn : 1 ≤ n) (q : ZMod 2) (l₁ l₂ ω : K) (s : ℕ) :
    finrank K ((extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity 0) =
        (n - 1) / 2 + (if q = 0 then 1 else 0) ∧
      finrank K ((extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity 1) =
        n / 2 + (if q = 1 then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ r, finrank K ((extTable K (m + 1) cNFs (fun i => i) q l₁ l₂ ω s).parity r) =
      finrank K ((NFs K m).parity r) + (if q = r then 1 else 0) := by
    intro r
    rw [Table.finrank_parity, Table.finrank_parity, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : (i : ℕ) + 1 ≠ m + 1 := by have := i.isLt; omega
      simp only [extTable, NFs, Table.ofNat, Fin.val_castSucc, this, ite_false]
      congr
    · simp only [extTable, Table.ofNat, Fin.val_last, ite_true]
  rw [key, key, NFs.finrank_parity_zero, NFs.finrank_parity_one]
  exact ⟨rfl, rfl⟩

theorem natCast_zmod2_of_even {m : ℕ} (h : Even m) : (m : ZMod 2) = 0 :=
  zmod2_natCast_eq_zero.2 (Nat.even_iff.1 h)

theorem natCast_zmod2_of_odd {m : ℕ} (h : Odd m) : (m : ZMod 2) = 1 :=
  zmod2_natCast_eq_one.2 (Nat.odd_iff.1 h)

theorem odd_pred_of_even (hn : 5 ≤ n) (hp : Even n) : Odd (n - 1) := by
  rw [Nat.even_iff] at hp
  rw [Nat.odd_iff]
  omega

theorem even_pred_of_odd (hp : Odd n) : Even (n - 1) := by
  rw [Nat.odd_iff] at hp
  rw [Nat.even_iff]
  omega

/-- Lemma (fs:lem:exist) for `E^n_α`: a Zinbiel superalgebra. -/
theorem famE_isZinbielSuperalgebra (hn : 5 ≤ n) (α : K) :
    IsZinbielSuperalgebra (famE K n α).parity := by
  have hZ := extNF_isZinbiel K n (by omega) (fun _ => 0) 1 0 α
  have hS : IsSuperalgebra (famE K n α).parity :=
    ext_isSuperalgebra _ _ _ _ _ _ _ (by omega) (by omega) (fun _ _ => (add_zero 0).symm)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => by decide)
  refine isZinbielSuperalgebra_of_basis hS (famE K n α).e (famE K n α).par (fun i => ?_)
    fun i j k => ?_
  · rw [Table.parity_eq_span]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  have h := hZ ((famE K n α).e i) ((famE K n α).e j) ((famE K n α).e k)
  by_cases hjk : (j : ℕ) + 1 = n ∧ (k : ℕ) + 1 = n
  · have hi := i.isLt
    obtain rfl : j = k := Fin.ext (by omega)
    have hw : (famE K n α).e i * ((famE K n α).e j * (famE K n α).e j) = 0 := by
      rw [← Table.vec_succ, ← Table.vec_succ, hjk.1, famE,
        ext_last_mul_last _ _ _ _ _ _ _ (by omega), mul_smul_comm]
      rcases (show (i : ℕ) + 1 ≤ n by omega).lt_or_eq with hi' | hi'
      · rw [ext_mul_eq_zero _ _ _ _ _ _ _ hi' (by omega) (by omega), smul_zero]
      · rw [hi', ext_last_mul _ _ _ _ _ _ _ (by omega) (by omega), smul_zero]
    refine h.trans ?_
    change (famE K n α).e i * ((famE K n α).e j * (famE K n α).e j) +
      (famE K n α).e i * ((famE K n α).e j * (famE K n α).e j) = _
    rw [hw, smul_zero]
  · have : koszulSign ((famE K n α).par j) ((famE K n α).par k) = 1 := by
      simp only [koszulSign, famE, extTable, Table.ofNat]
      refine ite_eq_right fun hh => hjk ⟨?_, ?_⟩
      · by_contra h'
        simp [h'] at hh
      · by_contra h'
        simp [h'] at hh
    rw [this, one_smul]
    exact h

/-- Lemma (fs:lem:exist) for `A^n_l`: a Zinbiel superalgebra. -/
theorem famA_isZinbielSuperalgebra (hn : 5 ≤ n) (hp : Even n) (l : K) :
    IsZinbielSuperalgebra (famA K n l).parity := by
  exact extNFs_isZinbielSuperalgebra hn _ _ _ _ _
    (fun _ => by rw [natCast_zmod2_of_odd (odd_pred_of_even hn hp), zero_add])
    (fun h => absurd rfl h) (fun h => absurd rfl h) (Or.inl rfl)

/-- Lemma (fs:lem:exist) for `B^n_{l,ω}`: a Zinbiel superalgebra. -/
theorem famB_isZinbielSuperalgebra (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    IsZinbielSuperalgebra (famB K n l ω).parity := by
  have h := natCast_zmod2_of_even (even_pred_of_odd hp)
  exact extNFs_isZinbielSuperalgebra hn _ _ _ _ _ (fun h => absurd rfl h) (fun _ => h)
    (fun _ => h) (Or.inl rfl)

/-- Lemma (fs:lem:exist) for `C^n_{l,ω}`: a Zinbiel superalgebra. -/
theorem famC_isZinbielSuperalgebra (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    IsZinbielSuperalgebra (famC K n l ω).parity := by
  have h := natCast_zmod2_of_even (even_pred_of_odd hp)
  exact extNFs_isZinbielSuperalgebra hn _ _ _ _ _ (fun _ => by rw [h]; decide)
    (fun h => absurd rfl h) (fun _ => h) (Or.inl rfl)

/-- Lemma (fs:lem:exist) for `D^n_{l,ω}`: a Zinbiel superalgebra. -/
theorem famD_isZinbielSuperalgebra (hn : 5 ≤ n) (hp : Even n) (l ω : K) :
    IsZinbielSuperalgebra (famD K n l ω).parity := by
  exact extNFs_isZinbielSuperalgebra hn _ _ _ _ _ (fun h => absurd rfl h)
    (fun _ => natCast_zmod2_of_odd (odd_pred_of_even hn hp))
    (fun _ => natCast_zmod2_of_even (by rw [Nat.even_iff] at hp ⊢; omega))
    (Or.inr ⟨rfl, rfl, hp⟩)

/-- Lemma (fs:lem:exist): `E^n_α` is filiform. -/
theorem famE_isFiliform (hn : 5 ≤ n) (α : K) : IsFiliform K (famE K n α).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ (by omega) (fun j _ => cNF_one j) (by omega) (by omega)

/-- Lemma (fs:lem:exist): `A^n_l` is filiform. -/
theorem famA_isFiliform (hn : 5 ≤ n) (l : K) : IsFiliform K (famA K n l).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega)

/-- Lemma (fs:lem:exist): `B^n_{l,ω}` is filiform. -/
theorem famB_isFiliform (hn : 5 ≤ n) (l ω : K) : IsFiliform K (famB K n l ω).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega)

/-- Lemma (fs:lem:exist): `C^n_{l,ω}` is filiform. -/
theorem famC_isFiliform (hn : 5 ≤ n) (l ω : K) : IsFiliform K (famC K n l ω).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega)

/-- Lemma (fs:lem:exist): `D^n_{l,ω}` is filiform. -/
theorem famD_isFiliform (hn : 5 ≤ n) (l ω : K) : IsFiliform K (famD K n l ω).Alg n := by
  exact ext_isFiliform _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega)

/-- Lemma (fs:lem:exist): `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2` in `E^n_α`. -/
theorem famE_leftPow (hn : 5 ≤ n) (α : K) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K (famE K n α).Alg k =
      Submodule.span K ((famE K n α).vec '' Set.Icc k (n - 1)) := by
  exact ext_leftPow _ _ _ _ _ _ _ (by omega) (fun j _ => cNF_one j) (by omega) (by omega) hk

/-- Lemma (fs:lem:exist): `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2` in `A^n_l`. -/
theorem famA_leftPow (hn : 5 ≤ n) (l : K) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K (famA K n l).Alg k =
      Submodule.span K ((famA K n l).vec '' Set.Icc k (n - 1)) := by
  exact ext_leftPow _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega) hk

/-- Lemma (fs:lem:exist): `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2` in `B^n_{l,ω}`. -/
theorem famB_leftPow (hn : 5 ≤ n) (l ω : K) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K (famB K n l ω).Alg k =
      Submodule.span K ((famB K n l ω).vec '' Set.Icc k (n - 1)) := by
  exact ext_leftPow _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega) hk

/-- Lemma (fs:lem:exist): `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2` in `C^n_{l,ω}`. -/
theorem famC_leftPow (hn : 5 ≤ n) (l ω : K) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K (famC K n l ω).Alg k =
      Submodule.span K ((famC K n l ω).vec '' Set.Icc k (n - 1)) := by
  exact ext_leftPow _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega) hk

/-- Lemma (fs:lem:exist): `Z^k = ⟨e_k, …, e_{n-1}⟩` for `k ≥ 2` in `D^n_{l,ω}`. -/
theorem famD_leftPow (hn : 5 ≤ n) (l ω : K) {k : ℕ} (hk : 2 ≤ k) :
    leftPow K (famD K n l ω).Alg k =
      Submodule.span K ((famD K n l ω).vec '' Set.Icc k (n - 1)) := by
  exact ext_leftPow _ _ _ _ _ _ _ (by omega) cNFs_one' (by omega) (by omega) hk

/-! The dimensions of the even and odd parts (table fs:tab:main). -/

theorem famE_finrank (hn : 5 ≤ n) (α : K) :
    finrank K ((famE K n α).parity 0) = n - 1 ∧ finrank K ((famE K n α).parity 1) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ r, finrank K ((famE K (m + 1) α).parity r) =
      (if (0 : ZMod 2) = r then m else 0) + (if (1 : ZMod 2) = r then 1 else 0) := by
    intro r
    rw [Table.finrank_parity, Fin.sum_univ_castSucc]
    congr 1
    · rw [show (if (0 : ZMod 2) = r then m else 0) =
          ∑ _i : Fin m, if (0 : ZMod 2) = r then 1 else 0 by
        split_ifs <;> simp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (i : ℕ) + 1 ≠ m + 1 := by have := i.isLt; omega
      simp only [famE, extTable, Table.ofNat, Fin.val_castSucc, this, ite_false]
    · simp only [famE, extTable, Table.ofNat, Fin.val_last, ite_true]
  rw [key, key]
  simp

theorem famA_finrank (hn : 5 ≤ n) (hp : Even n) (l : K) :
    finrank K ((famA K n l).parity 0) = n / 2 ∧ finrank K ((famA K n l).parity 1) = n / 2 := by
  have h := extNFs_finrank (K := K) (n := n) (by omega) 0 l 0 0 (n - 1)
  rw [Nat.even_iff] at hp
  simp only [zero_ne_one, ite_true, ite_false, add_zero] at h
  exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

theorem famB_finrank (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    finrank K ((famB K n l ω).parity 0) = (n + 1) / 2 ∧
      finrank K ((famB K n l ω).parity 1) = (n - 1) / 2 := by
  have h := extNFs_finrank (K := K) (n := n) (by omega) 0 0 l ω (n - 1)
  rw [Nat.odd_iff] at hp
  simp only [zero_ne_one, ite_true, ite_false, add_zero] at h
  exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

theorem famC_finrank (hn : 5 ≤ n) (hp : Odd n) (l ω : K) :
    finrank K ((famC K n l ω).parity 0) = (n - 1) / 2 ∧
      finrank K ((famC K n l ω).parity 1) = (n + 1) / 2 := by
  have h := extNFs_finrank (K := K) (n := n) (by omega) 1 l 0 ω (n - 1)
  rw [Nat.odd_iff] at hp
  simp only [one_ne_zero, ite_true, ite_false, add_zero] at h
  exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

theorem famD_finrank (hn : 5 ≤ n) (hp : Even n) (l ω : K) :
    finrank K ((famD K n l ω).parity 0) = n / 2 - 1 ∧
      finrank K ((famD K n l ω).parity 1) = n / 2 + 1 := by
  have h := extNFs_finrank (K := K) (n := n) (by omega) 1 0 l ω (n - 2)
  rw [Nat.even_iff] at hp
  simp only [one_ne_zero, ite_true, ite_false, add_zero] at h
  exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

/-- Lemma (fs:lem:exist): the odd parts are nonzero. -/
theorem famE_parity_one_ne_bot (hn : 5 ≤ n) (α : K) : (famE K n α).parity 1 ≠ ⊥ := by
  intro h
  have := ext_last_mem_parity cNF (fun _ => 0) 1 0 0 α (n - 1) (by omega : 1 ≤ n)
  refine (famE K n α).vec_ne_zero (k := n) (by omega) le_rfl ((Submodule.mem_bot K).1 ?_)
  rw [← h]
  exact this

theorem famA_parity_one_ne_bot (hn : 5 ≤ n) (l : K) : (famA K n l).parity 1 ≠ ⊥ := by
  intro h
  have := ext_vec_mem_parity cNFs (fun i => i) 0 l 0 0 (n - 1) (k := 1) le_rfl (by omega : 1 < n)
  refine (famA K n l).vec_ne_zero (k := 1) le_rfl (by omega) ((Submodule.mem_bot K).1 ?_)
  rw [← h, ← Nat.cast_one]
  exact this

theorem famB_parity_one_ne_bot (hn : 5 ≤ n) (l ω : K) : (famB K n l ω).parity 1 ≠ ⊥ := by
  intro h
  have := ext_vec_mem_parity cNFs (fun i => i) 0 0 l ω (n - 1) (k := 1) le_rfl (by omega : 1 < n)
  refine (famB K n l ω).vec_ne_zero (k := 1) le_rfl (by omega) ((Submodule.mem_bot K).1 ?_)
  rw [← h, ← Nat.cast_one]
  exact this

theorem famC_parity_one_ne_bot (hn : 5 ≤ n) (l ω : K) : (famC K n l ω).parity 1 ≠ ⊥ := by
  intro h
  have := ext_vec_mem_parity cNFs (fun i => i) 1 l 0 ω (n - 1) (k := 1) le_rfl (by omega : 1 < n)
  refine (famC K n l ω).vec_ne_zero (k := 1) le_rfl (by omega) ((Submodule.mem_bot K).1 ?_)
  rw [← h, ← Nat.cast_one]
  exact this

theorem famD_parity_one_ne_bot (hn : 5 ≤ n) (l ω : K) : (famD K n l ω).parity 1 ≠ ⊥ := by
  intro h
  have := ext_vec_mem_parity cNFs (fun i => i) 1 0 l ω (n - 2) (k := 1) le_rfl (by omega : 1 < n)
  refine (famD K n l ω).vec_ne_zero (k := 1) le_rfl (by omega) ((Submodule.mem_bot K).1 ?_)
  rw [← h, ← Nat.cast_one]
  exact this

end ZinbielGradings
