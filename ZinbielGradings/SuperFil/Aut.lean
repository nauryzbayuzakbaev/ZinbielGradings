import ZinbielGradings.Filiform.Normal
import ZinbielGradings.SuperFil.Main

/-!
# Automorphisms of the filiform Zinbiel superalgebras (Section 5.6)

Lemma (gs:lem:powers), Proposition (gs:prop:diag) and Proposition (gs:prop:psi).  The five families
of (fs:def:list) are treated simultaneously as the algebras `extTable K n c p q l₁ l₂ ω s`; the
properties of the families which are used in the proofs are collected in `SFil.Adm`.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

/-! ### The parameters of the superalgebras -/

namespace FilName

variable {K : Type*} [Field K]

/-- The parity `p = |e_1|`: `0` for `E^n_α` and `1` otherwise. -/
def headParity : FilName K → ZMod 2
  | E _ => 0
  | _ => 1

/-- The constants `γ(i, j)` of (gs:lem:powers): `binom(i+j-1, j)` for `E^n_α` and `c(i, j)`
otherwise. -/
def coeff : FilName K → ℕ → ℕ → ℕ
  | E _ => cNF
  | _ => cNFs

/-- The parities of `e_1, …, e_{n-1}`. -/
def par : FilName K → ℕ → ZMod 2
  | E _ => fun _ => 0
  | _ => fun i => i

/-- The parity of `e_n`. -/
def lastParity : FilName K → ZMod 2
  | E _ => 1
  | A _ => 0
  | B _ _ => 0
  | C _ _ => 1
  | D _ _ => 1

/-- The coefficient in `e_n e_1 = l₁ e_{n-1}`. -/
def l₁ : FilName K → K
  | A l => l
  | C l _ => l
  | _ => 0

/-- The coefficient in `e_n e_2 = l₂ e_{n-1}`. -/
def l₂ : FilName K → K
  | B l _ => l
  | D l _ => l
  | _ => 0

/-- The coefficient in `e_n e_n = ω e_s`. -/
def om : FilName K → K
  | E α => α
  | A _ => 0
  | B _ ω => ω
  | C _ ω => ω
  | D _ ω => ω

/-- The index `s` in `e_n e_n = ω e_s`. -/
def idx (n : ℕ) : FilName K → ℕ
  | D _ _ => n - 2
  | _ => n - 1

theorem table_eq (n : ℕ) (r : FilName K) :
    r.table n = extTable K n r.coeff r.par r.lastParity r.l₁ r.l₂ r.om (r.idx n) := by
  cases r <;> rfl

end FilName

namespace SFil

variable {K : Type*} [Field K] {n : ℕ}

/-- The properties of the families `E`, `A`, `B`, `C`, `D` used in the proofs of Section 5.6. -/
structure Adm (K : Type*) [Field K] (n : ℕ) (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2)
    (l₁ l₂ ω : K) (s : ℕ) : Prop where
  hn : 5 ≤ n
  zinbiel : IsZinbielSuperalgebra (extTable K n c p q l₁ l₂ ω s).parity
  c_one : ∀ j, 1 ≤ j → c 1 j = 1
  idx : s = n - 1 ∨ s = n - 2 ∧ 6 ≤ n
  par : ∀ k, p k = k • p 1
  powers : ∀ u ∈ (extTable K n c p q l₁ l₂ ω s).parity (p 1), ∀ i j, 1 ≤ i → 1 ≤ j →
    lpow u i * lpow u j = (c i j : K) • lpow u (i + j)
  two : l₂ ≠ 0 → p 2 ≠ p 1
  pred : s = n - 2 → p (n - 1) ≠ p (n - 2)
  kappa : ω ≠ 0 → q = p 1 → s = n - 1 → c (n - 2) 1 = 1 ∧ p (n - 2) = q
  last : ω ≠ 0 → s = n - 2 → l₁ = 0 ∧ l₂ = 0 ∧ (c (n - 3) 2 : K) ≠ 0 ∧ q = p 1 ∧ p (n - 3) = q ∧
    p (n - 1) = q

theorem adm [CharZero K] (hn : 5 ≤ n) {r : FilName K} (hr : r ∈ FilName.list K n) :
    Adm K n r.coeff r.par r.lastParity r.l₁ r.l₂ r.om (r.idx n) := by
  have hZ := (list_isFiliform hn hr).1
  rw [r.table_eq n] at hZ
  have hodd : ∀ k : ℕ, (k : ZMod 2) = k • ((1 : ℕ) : ZMod 2) := fun k => by simp
  have hpow : ∀ {q : ZMod 2} {l₁ l₂ ω : K} {s : ℕ},
      IsZinbielSuperalgebra (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity →
      ∀ u ∈ (extTable K n cNFs (fun i => i) q l₁ l₂ ω s).parity ((1 : ℕ) : ZMod 2), ∀ i j,
      1 ≤ i → 1 ≤ j → lpow u i * lpow u j = (cNFs i j : K) • lpow u (i + j) :=
    fun hZ u hu i j hi hj => lpow_mul_lpow_of_odd hZ (by simpa using hu) hi hj
  have h21 : ((2 : ℕ) : ZMod 2) ≠ ((1 : ℕ) : ZMod 2) := by decide
  cases r with
  | E α =>
    exact ⟨hn, hZ, fun j _ => cNF_one j, Or.inl rfl, fun k => (smul_zero k).symm,
      fun u hu i j hi hj => lpow_mul_lpow_of_even hZ hu hi hj, fun h => absurd rfl h,
      fun h => by simp only [FilName.idx] at h; omega, fun _ h =>
        absurd h (by change (1 : ZMod 2) ≠ 0; decide),
      fun _ h => by simp only [FilName.idx] at h; omega⟩
  | A l =>
    exact ⟨hn, hZ, cNFs_one', Or.inl rfl, hodd, hpow hZ, fun h => absurd rfl h,
      fun h => by simp only [FilName.idx] at h; omega, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
  | B l ω =>
    exact ⟨hn, hZ, cNFs_one', Or.inl rfl, hodd, hpow hZ, fun _ => h21,
      fun h => by simp only [FilName.idx] at h; omega, fun _ h => absurd h (by
        change (0 : ZMod 2) ≠ ((1 : ℕ) : ZMod 2); decide),
      fun _ h => by simp only [FilName.idx] at h; omega⟩
  | C l ω =>
    have hp := Nat.not_even_iff_odd.1 (FilName.C_mem_list.1 hr).1
    rw [Nat.odd_iff] at hp
    refine ⟨hn, hZ, cNFs_one', Or.inl rfl, hodd, hpow hZ, fun h => absurd rfl h,
      fun h => by simp only [FilName.idx] at h; omega, fun _ _ _ => ⟨?_, ?_⟩,
      fun _ h => by simp only [FilName.idx] at h; omega⟩
    · change cNFs (n - 2) 1 = 1
      rw [cNFs_one_right (by omega), ite_eq_left (by omega)]
    · exact zmod2_natCast_eq_one.2 (by omega)
  | D l ω =>
    have hD := FilName.D_mem_list.1 hr
    have hp := hD.1
    rw [Nat.even_iff] at hp
    refine ⟨hn, hZ, cNFs_one', Or.inr ⟨rfl, by omega⟩, hodd, hpow hZ, fun _ => h21, fun _ => ?_,
      fun _ _ h => by simp only [FilName.idx] at h; omega, fun hω _ => ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change ((n - 1 : ℕ) : ZMod 2) ≠ ((n - 2 : ℕ) : ZMod 2)
      rw [zmod2_natCast_eq_one.2 (by omega), zmod2_natCast_eq_zero.2 (by omega)]
      decide
    · have := hD.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
      change l = 0
      change ω ≠ 0 at hω
      rcases this with h | h | h
      · exact h.1
      · exact absurd h.2 hω
      · exact h.1
    · obtain ⟨m, hm⟩ : ∃ m, n - 3 = 2 * m + 1 := ⟨(n - 4) / 2, by omega⟩
      have := cNFs_odd_even' m 1 le_rfl
      rw [mul_one, Nat.choose_one_right] at this
      change (cNFs (n - 3) 2 : K) ≠ 0
      rw [hm, this]
      exact Nat.cast_ne_zero.2 (by omega)
    · rfl
    · exact zmod2_natCast_eq_one.2 (by omega)
    · exact zmod2_natCast_eq_one.2 (by omega)

section General

variable {c : ℕ → ℕ → ℕ} {p : ℕ → ZMod 2} {q : ZMod 2} {l₁ l₂ ω : K} {s : ℕ}

local notation "T" => extTable K n c p q l₁ l₂ ω s
local notation "E" => extE (n := n) c p q l₁ l₂ ω s

namespace Adm

theorem four_le (h : Adm K n c p q l₁ l₂ ω s) : 4 ≤ s := by
  have := h.hn
  rcases h.idx with h | h <;> omega

theorem lt (h : Adm K n c p q l₁ l₂ ω s) : s < n := by
  have := h.hn
  rcases h.idx with h | h <;> omega

theorem le_add (h : Adm K n c p q l₁ l₂ ω s) : n ≤ s + 2 := by
  have := h.hn
  rcases h.idx with h | h <;> omega

theorem ext (h : Adm K n c p q l₁ l₂ ω s) : ExtData (T).parity n E ((T).vec n) l₁ l₂ ω s :=
  extTable_extData _ _ _ _ _ _ _ h.hn h.c_one (by have := h.four_le; omega) h.lt h.zinbiel

theorem super (h : Adm K n c p q l₁ l₂ ω s) : IsSuperalgebra (T).parity := h.zinbiel.isSuperalgebra

theorem mem_leftPow_iff (h : Adm K n c p q l₁ l₂ ω s) {k : ℕ} (hk : 2 ≤ k) (x : (T).Alg) :
    x ∈ leftPow K (T).Alg k ↔
      ∀ m, 1 ≤ m → m ≤ n → (m < k ∨ m = n) → (T).coord m x = 0 := by
  have h1 := h.hn
  have h2 := h.four_le
  rw [ext_leftPow _ _ _ _ _ _ _ (by omega) h.c_one (by omega) h.lt hk, Table.mem_span_vec_iff]
  refine forall₃_congr fun m hm hmn => ?_
  rw [Set.mem_Icc]
  exact ⟨fun H h' => H (by omega), fun H h' => H (by omega)⟩

theorem vec_mem_parity (_ : Adm K n c p q l₁ l₂ ω s) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (T).vec k ∈ (T).parity (p k) := ext_vec_mem_parity _ _ _ _ _ _ _ hk hkn

theorem last_mem_parity (h : Adm K n c p q l₁ l₂ ω s) : (T).vec n ∈ (T).parity q :=
  ext_last_mem_parity _ _ _ _ _ _ _ (by have := h.hn; omega)

/-- The coordinates of a homogeneous element. -/
theorem coord_eq_zero (_ : Adm K n c p q l₁ l₂ ω s) {i : ZMod 2} {x : (T).Alg}
    (hx : x ∈ (T).parity i) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hi : p k ≠ i) :
    (T).coord k x = 0 := by
  rw [Table.coord_apply, dite_eq_left ⟨hk, hkn.le⟩]
  refine hx _ ?_
  change (if k - 1 + 1 = n then q else p (k - 1 + 1)) ≠ i
  rwa [show k - 1 + 1 = k by omega, ite_eq_right hkn.ne]

theorem coord_last_eq_zero (h : Adm K n c p q l₁ l₂ ω s) {i : ZMod 2} {x : (T).Alg}
    (hx : x ∈ (T).parity i) (hi : q ≠ i) : (T).coord n x = 0 := by
  have := h.hn
  rw [Table.coord_apply, dite_eq_left ⟨by omega, le_rfl⟩]
  refine hx _ ?_
  change (if n - 1 + 1 = n then q else p (n - 1 + 1)) ≠ i
  rwa [ite_eq_left (by omega)]

/-- `x ∈ c_1(x) e_1 + c_n(x) e_n + Z²`. -/
theorem sub_mem_two (h : Adm K n c p q l₁ l₂ ω s) (x : (T).Alg) :
    x - ((T).coord 1 x • E 1 + (T).coord n x • (T).vec n) ∈ leftPow K (T).Alg 2 := by
  have := h.hn
  rw [h.mem_leftPow_iff le_rfl, extE_of_lt _ _ _ _ _ _ _ (by omega)]
  intro m hm hmn hm2
  rw [map_sub, map_add, map_smul, map_smul, Table.coord_vec, Table.coord_vec]
  obtain rfl | rfl : m = 1 ∨ m = n := by omega
  · simp [show 1 ≤ n by omega, show 1 ≠ n by omega]
  · simp [show 1 ≤ m by omega, show m ≠ 1 by omega]

theorem lpow_mem_parity (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (hu : u ∈ (T).parity (p 1))
    {k : ℕ} (hk : 1 ≤ k) : lpow u k ∈ (T).parity (p k) := by
  rw [h.par k]
  exact lpow_mem h.super hu hk

/-- (gs:lem:powers), (A). -/
theorem lpow_sub_mem (h : Adm K n c p q l₁ l₂ ω s) (u : (T).Alg) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k < n) :
    lpow u k - (T).coord 1 u ^ k • (T).vec k ∈ leftPow K (T).Alg (k + 1) := by
  rw [← extE_of_lt c p q l₁ l₂ ω s hkn]
  exact h.ext.lpow_sub_mem h.hn h.four_le (h.sub_mem_two u) hk

theorem lpow_eq_zero (h : Adm K n c p q l₁ l₂ ω s) (u : (T).Alg) {k : ℕ} (hk : n ≤ k) :
    lpow u k = 0 :=
  lpow_eq_zero_of_le h.ext.filiform (by have := h.hn; omega) u hk

theorem lpow_top (h : Adm K n c p q l₁ l₂ ω s) (u : (T).Alg) :
    lpow u (n - 1) = (T).coord 1 u ^ (n - 1) • (T).vec (n - 1) := by
  have := h.hn
  rw [h.ext.lpow_top h.hn h.four_le (h.sub_mem_two u), extE_of_lt _ _ _ _ _ _ _ (by omega)]

/-- (gs:lem:powers), (C): the equality `ℓ_{N-1}(u) = e_{N-1}`. -/
theorem lpow_pred (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (hu : u ∈ (T).parity (p 1))
    (ha : (T).coord 1 u = 1) (hp : p (n - 1) ≠ p (n - 2)) :
    lpow u (n - 2) = (T).vec (n - 2) := by
  have hn := h.hn
  have h1 := h.lpow_sub_mem u (k := n - 2) (by omega) (by omega)
  rw [ha, one_pow, one_smul, h.mem_leftPow_iff (by omega)] at h1
  have h2 : lpow u (n - 2) - (T).vec (n - 2) ∈ (T).parity (p (n - 2)) :=
    sub_mem (h.lpow_mem_parity hu (by omega)) (h.vec_mem_parity (by omega) (by omega))
  refine sub_eq_zero.1 (Table.ext_coord _ fun k hk hkn => ?_)
  rw [map_zero]
  by_cases hk' : k = n - 1
  · subst hk'
    exact h.coord_eq_zero h2 hk (by omega) hp
  · exact h1 k hk hkn (by omega)

/-- The elements `ℓ_k(u)` generate the filtration. -/
theorem lpow_not_mem (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (ha : (T).coord 1 u ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) : lpow u k ∉ leftPow K (T).Alg (k + 1) := by
  have hn := h.hn
  intro hm
  rcases hk.eq_or_lt with rfl | hk2
  · exact ha ((h.mem_leftPow_iff le_rfl _).1 hm 1 le_rfl (by omega) (by omega))
  · have h1 := sub_mem hm (h.lpow_sub_mem u hk2 (by omega))
    rw [sub_sub_cancel, h.mem_leftPow_iff (by omega)] at h1
    have := h1 k hk (by omega) (by omega)
    rw [map_smul, Table.coord_vec, ite_eq_left ⟨hk, by omega, rfl⟩, smul_eq_mul, mul_one] at this
    exact pow_ne_zero k ha this

theorem two_eq_span (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (ha : (T).coord 1 u ≠ 0) :
    leftPow K (T).Alg 2 = Submodule.span K (lpow u '' Set.Icc 2 (n - 1)) :=
  leftPow_eq_span_chain h.ext.filiform (by have := h.hn; omega)
    (fun _ hk hkn => h.lpow_not_mem ha hk hkn) le_rfl

/-- `e_n z = c_2(z) e_n e_2` for `z ∈ Z²`. -/
theorem last_mul (h : Adm K n c p q l₁ l₂ ω s) {z : (T).Alg} (hz : z ∈ leftPow K (T).Alg 2) :
    (T).vec n * z = ((T).coord 2 z * l₂) • (T).vec (n - 1) := by
  have hn := h.hn
  have h1 : z - (T).coord 2 z • E 2 ∈ leftPow K (T).Alg 3 := by
    rw [h.mem_leftPow_iff (by omega), extE_of_lt _ _ _ _ _ _ _ (by omega)]
    intro m hm hmn hm3
    rw [map_sub, map_smul, Table.coord_vec]
    by_cases h2 : m = 2
    · subst h2
      simp [show 2 ≤ n by omega]
    · rw [(h.mem_leftPow_iff le_rfl z).1 hz m hm hmn (by omega), ite_eq_right (by omega), smul_zero,
        sub_zero]
  have h2 := h.ext.f_mul h1
  rw [mul_sub, mul_smul_comm, h.ext.last_two, smul_smul, sub_eq_zero,
    extE_of_lt _ _ _ _ _ _ _ (by omega)] at h2
  exact h2

/-- The common generalization of the automorphisms `ψ_u` (gs:prop:psi) and `θ` (Step 4 of the proof
of gs:thm:normal). -/
theorem exists_aut (h : Adm K n c p q l₁ l₂ ω s) {u : (T).Alg} (hu : u ∈ (T).parity (p 1))
    (ha : (T).coord 1 u = 1) (hD : s = n - 2 → ω * (T).coord n u = 0) {ν : K}
    (hν : ν ≠ 0 → p (n - 1) = q) :
    ∃ φ ∈ superAut (T).parity, (∀ k, 1 ≤ k → k < n → φ ((T).vec k) = lpow u k) ∧
      φ ((T).vec n) =
        (T).vec n - (ω * (T).coord n u) • (T).vec (n - 2) + ν • (T).vec (n - 1) := by
  have hn := h.hn
  have hX := h.ext
  have hE : ∀ {k}, k < n → E k = (T).vec k := fun hk => extE_of_lt _ _ _ _ _ _ _ hk
  have hu2 := h.sub_mem_two u
  rw [ha] at hu2
  set r := (T).coord n u with hr
  have hκ : ω * r = 0 ∨ (s = n - 1 ∧ c (n - 2) 1 = 1 ∧ p (n - 2) = q) := by
    by_cases hω : ω = 0
    · left; rw [hω, zero_mul]
    · by_cases hq : q = p 1
      · rcases h.idx with hs | hs
        · exact Or.inr ⟨hs, h.kappa hω hq hs⟩
        · exact Or.inl (hD hs.1)
      · left; rw [hr, h.coord_last_eq_zero hu hq, mul_zero]
  have hmem : ∀ {k}, 1 ≤ k → k < n → (T).vec k ∈ leftPow K (T).Alg k := fun hk hkn => by
    rw [← hE hkn]; exact hX.mem hk
  -- the summand `g` of the image of `e_n`
  obtain ⟨g, hg⟩ : ∃ g, g = ν • (T).vec (n - 1) - (ω * r) • (T).vec (n - 2) := ⟨_, rfl⟩
  have hF : (T).vec n - (ω * r) • (T).vec (n - 2) + ν • (T).vec (n - 1) = (T).vec n + g := by
    rw [hg]; abel
  rw [hF]
  have hg2 : g ∈ leftPow K (T).Alg (n - 2) := by
    rw [hg]
    exact sub_mem (Submodule.smul_mem _ _ (leftPow_anti (by omega) (by omega : n - 2 ≤ n - 1)
      (hmem (by omega) (by omega)))) (Submodule.smul_mem _ _ (hmem (by omega) (by omega)))
  have hgf : g * (T).vec n = 0 := hX.mul_f (leftPow_anti (by omega) (by omega) hg2)
  have hfg : (T).vec n * g = 0 := hX.f_mul (leftPow_anti (by omega) (by omega) hg2)
  have hgz : ∀ {z}, z ∈ leftPow K (T).Alg 2 → g * z = 0 := fun hz =>
    hX.eq_zero hn le_rfl (hX.mul_mem (by omega) (by omega) (by omega) (by omega) hg2 hz)
  have hzg : ∀ {z}, z ∈ leftPow K (T).Alg 2 → z * g = 0 := fun hz =>
    hX.eq_zero hn le_rfl (hX.mul_mem (by omega) (by omega) (by omega) (by omega) hz hg2)
  have hl2 : ∀ {k}, 2 ≤ k → lpow u k ∈ leftPow K (T).Alg 2 := fun {k} hk =>
    leftPow_anti (by omega) hk (lpow_mem_leftPow u (by omega))
  have hl3 : ∀ {k}, 3 ≤ k → lpow u k ∈ leftPow K (T).Alg 3 := fun {k} hk =>
    leftPow_anti (by omega) hk (lpow_mem_leftPow u (by omega))
  have htop : lpow u (n - 1) = (T).vec (n - 1) := by
    rw [h.lpow_top, ha, one_pow, one_smul]
  -- `u e_{n-1} = 0`, `u e_{n-2} = e_{n-1}`
  have hu1 : u * (T).vec (n - 1) = 0 :=
    hX.eq_zero hn le_rfl (hX.mul_mem le_rfl (by omega) (by omega) (by omega)
      (Filtration.mem_one u) (hmem (by omega) (by omega)))
  have hu2' : u * (T).vec (n - 2) = (T).vec (n - 1) := by
    have := hX.eq_zero hn (by omega) (hX.X_mul_E hn hu2 (by omega : 1 ≤ n - 2))
    rw [one_smul, show n - 2 + 1 = n - 1 by omega, hE (by omega), hE (by omega)] at this
    exact sub_eq_zero.1 this
  have huf : u * (T).vec n = (r * ω) • (T).vec s := by
    rw [hX.X_mul_f hu2, hE h.lt]
  have huF : u * ((T).vec n + g) = 0 := by
    rw [mul_add, huf, hg, mul_sub, mul_smul_comm, mul_smul_comm, hu1, hu2', smul_zero, zero_sub,
      mul_comm r ω]
    rcases hκ with h0 | ⟨rfl, -⟩
    · simp [h0]
    · exact add_neg_cancel _
  have hgu : g * u = -((ω * r) • (T).vec s) := by
    have e1 : g * (u - ((1 : K) • E 1 + r • (T).vec n)) = 0 := hgz hu2
    rw [mul_sub, mul_add, mul_smul_comm, mul_smul_comm, hgf, smul_zero, add_zero, one_smul,
      sub_eq_zero] at e1
    have e2 : (T).vec (n - 1) * E 1 = 0 :=
      hX.eq_zero hn le_rfl (hX.mul_mem (by omega) le_rfl (by omega) (by omega)
        (hmem (by omega) (by omega)) (Filtration.mem_one _))
    rw [e1, hg, sub_mul, smul_mul_assoc, smul_mul_assoc, e2, smul_zero, zero_sub]
    rcases hκ with h0 | ⟨rfl, hc, -⟩
    · simp [h0]
    · rw [← hE (by omega : n - 2 < n), extE_mul _ _ _ _ _ _ _ (by omega) le_rfl, hc, Nat.cast_one,
        one_smul, show n - 2 + 1 = n - 1 by omega, hE (by omega)]
  have hfu : (T).vec n * u = l₁ • (T).vec (n - 1) + (ω * r) • (T).vec s := by
    have e1 := h.last_mul hu2
    have e2 : (T).coord 2 (u - ((1 : K) • E 1 + r • (T).vec n)) * l₂ = 0 := by
      by_cases hl : l₂ = 0
      · rw [hl, mul_zero]
      · rw [map_sub, map_add, map_smul, map_smul, hE (by omega), Table.coord_vec, Table.coord_vec,
          ite_eq_right (by omega), ite_eq_right (by omega),
          h.coord_eq_zero hu (by omega) (by omega) (h.two hl)]
        simp
    rw [e2, zero_smul, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, one_smul, hX.last_one,
      hX.last_last, sub_eq_zero, smul_smul, hE (by omega), hE h.lt, mul_comm r ω] at e1
    exact e1
  obtain ⟨φ, hφP, hφ, hφn⟩ := ext_superIso h.super (by omega) hX.filiform.finrank_eq c p q l₁ l₂ ω s
    (by have := h.four_le; omega) h.lt h.super (lpow u) ((T).vec n + g)
    (fun k hk => h.lpow_eq_zero u hk) (by
      set V := Submodule.span K (insert ((T).vec n + g) (lpow u '' Set.Icc 1 (n - 1)))
      have h1 : ∀ k, 1 ≤ k → k ≤ n - 1 → lpow u k ∈ V := fun k hk hkn =>
        Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, ⟨hk, hkn⟩, rfl⟩)
      have h3 : leftPow K (T).Alg 2 ≤ V := by
        rw [h.two_eq_span (u := u) (by rw [ha]; exact one_ne_zero), Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        exact h1 k (by have := hk.1; omega) hk.2
      have h2 : (T).vec n ∈ V := by
        have : (T).vec n + g ∈ V := Submodule.subset_span (Set.mem_insert _ _)
        have := sub_mem this (h3 (leftPow_anti (by omega) (by omega) hg2))
        rwa [add_sub_cancel_right] at this
      have h4 : E 1 ∈ V := by
        have e := sub_mem (sub_mem (h1 1 le_rfl (by omega)) (h3 hu2)) (Submodule.smul_mem V r h2)
        have : lpow u 1 - (u - ((1 : K) • E 1 + r • (T).vec n)) - r • (T).vec n = E 1 := by
          change u - _ - _ = _
          rw [one_smul]; abel
        rwa [this] at e
      intro x _
      rw [← sub_add_cancel x ((T).coord 1 x • E 1 + (T).coord n x • (T).vec n)]
      exact add_mem (h3 (h.sub_mem_two x))
        (add_mem (Submodule.smul_mem _ _ h4) (Submodule.smul_mem _ _ h2)))
    (fun i j hi _ hj _ => h.powers u hu i j hi hj)
    (fun i hi _ => by
      rcases hi.eq_or_lt with rfl | hi2
      · exact huF
      · rw [mul_add, hX.mul_f (hl2 hi2), hzg (hl2 hi2), add_zero])
    (by
      change ((T).vec n + g) * u = _
      rw [add_mul, hfu, hgu, htop, add_neg_cancel_right])
    (by
      have h2 := h.lpow_sub_mem u (k := 2) le_rfl (by omega)
      rw [ha, one_pow, one_smul] at h2
      have h2' := hX.f_mul h2
      rw [mul_sub, sub_eq_zero] at h2'
      rw [add_mul, hgz (hl2 le_rfl), add_zero, htop, h2', ← hE (by omega : 2 < n), hX.last_two,
        hE (by omega)])
    (fun k hk _ => by rw [add_mul, hX.f_mul (hl3 hk), hgz (hl2 (by omega)), add_zero])
    (by
      rw [add_mul, mul_add, mul_add, hfg, hgf,
        hgz (leftPow_anti (by omega) (by omega) hg2), hX.last_last, hE h.lt]
      simp only [add_zero]
      rcases h.idx with rfl | ⟨rfl, -⟩
      · rw [htop]
      · rw [h.lpow_pred hu ha (h.pred rfl)])
    (fun i hi _ => h.lpow_mem_parity hu hi)
    (by
      refine add_mem h.last_mem_parity ?_
      rw [hg]
      refine sub_mem ?_ ?_
      · by_cases h0 : ν = 0
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
        · have := h.vec_mem_parity (k := n - 1) (by omega) (by omega)
          rw [hν h0] at this
          exact Submodule.smul_mem _ _ this
      · rcases hκ with h0 | ⟨-, -, hp⟩
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
        · have := h.vec_mem_parity (k := n - 2) (by omega) (by omega)
          rw [hp] at this
          exact Submodule.smul_mem _ _ this)
  exact ⟨φ, hφP, hφ, hφn⟩

/-- Automorphisms and the elements `ℓ_k`. -/
theorem aut_apply_vec (h : Adm K n c p q l₁ l₂ ω s) (φ : (T).Alg ≃ₐ[K] (T).Alg) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) : φ ((T).vec k) = lpow (φ ((T).vec 1)) k := by
  rw [ext_vec_eq_lpow _ _ _ _ _ _ _ h.c_one hk hkn, map_lpow' φ _ hk]

/-- (gs:prop:diag): the images of `e_1` and `e_n`; moreover `c_k(φ(e_n)) = 0` for `k < s - 1`. -/
theorem aut_coord (h : Adm K n c p q l₁ l₂ ω s) (φ : (T).Alg ≃ₐ[K] (T).Alg) :
    (T).coord 1 (φ ((T).vec 1)) ≠ 0 ∧ (T).coord n (φ ((T).vec n)) ≠ 0 ∧
      ∀ k, 1 ≤ k → k + 1 < s → (T).coord k (φ ((T).vec n)) = 0 := by
  have hn := h.hn
  have hs := h.four_le
  have hsn := h.lt
  obtain ⟨ha, hb, -, κ, -, hκ, -⟩ := ext_transfer _ _ _ _ _ _ _ h.ext hn hs hsn h.le_add h.c_one φ
    (h.sub_mem_two _) (h.sub_mem_two _)
  refine ⟨ha, hb, fun k hk hks => ?_⟩
  have := (h.mem_leftPow_iff (by omega) _).1 hκ k hk (by omega) (by omega)
  rw [map_sub, map_sub, map_smul, map_smul, extE_of_lt _ _ _ _ _ _ _ (by omega), Table.coord_vec,
    Table.coord_vec, ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, smul_zero,
    sub_zero, sub_zero] at this
  exact this

/-- The diagonal coefficients of an automorphism. -/
theorem aut_coord_self (h : Adm K n c p q l₁ l₂ ω s) (φ : (T).Alg ≃ₐ[K] (T).Alg) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (T).coord k (φ ((T).vec k)) = (T).coord 1 (φ ((T).vec 1)) ^ k := by
  rcases hk.eq_or_lt with rfl | hk2
  · rw [pow_one]
  · have := (h.mem_leftPow_iff (by omega) _).1 (h.lpow_sub_mem (φ ((T).vec 1)) hk2 hkn) k hk hkn.le
      (by omega)
    rw [map_sub, map_smul, Table.coord_vec, ite_eq_left ⟨hk, hkn.le, rfl⟩, smul_eq_mul, mul_one,
      sub_eq_zero] at this
    rw [h.aut_apply_vec φ hk hkn, this]

theorem aut_coord_ne_zero (h : Adm K n c p q l₁ l₂ ω s) (φ : (T).Alg ≃ₐ[K] (T).Alg) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : (T).coord k (φ ((T).vec k)) ≠ 0 := by
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [h.aut_coord_self φ hk hkn]
    exact pow_ne_zero _ (h.aut_coord φ).1
  · exact (h.aut_coord φ).2.1

end Adm

end General

/-! ### The statements for the superalgebras of (fs:thm:main) -/

section Statements

variable [CharZero K] {r : FilName K}

/-- The facts listed at the beginning of Section 5.6: `e_N` annihilates `Z`, `e_k e_n = 0` for
`k ≤ N`, `e_n e_k = 0` for `k ≥ 3`, and `e_k = ℓ_k(e_1)`. -/
theorem products (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) :
    (∀ z : (r.table n).Alg, (r.table n).vec (n - 1) * z = 0 ∧ z * (r.table n).vec (n - 1) = 0) ∧
      (∀ k, 1 ≤ k → k < n → (r.table n).vec k * (r.table n).vec n = 0) ∧
      (∀ k, 3 ≤ k → k < n → (r.table n).vec n * (r.table n).vec k = 0) ∧
      ∀ k, 1 ≤ k → k < n → (r.table n).vec k = lpow ((r.table n).vec 1) k := by
  have h := adm hn hr
  have hT := r.table_eq n
  generalize r.table n = T at hT ⊢
  subst hT
  have hm := h.ext.mem (by omega : 1 ≤ n - 1)
  rw [extE_of_lt _ _ _ _ _ _ _ (by omega)] at hm
  refine ⟨fun z => ⟨?_, ?_⟩, fun k _ hk => ext_mul_last _ _ _ _ _ _ _ hk,
    fun k hk hkn => ext_last_mul _ _ _ _ _ _ _ hk hkn,
    fun k hk hkn => ext_vec_eq_lpow _ _ _ _ _ _ _ h.c_one hk hkn⟩
  · exact h.ext.eq_zero hn le_rfl (h.ext.mul_mem (by omega) le_rfl (by omega) (by omega) hm
      (Filtration.mem_one z))
  · exact h.ext.eq_zero hn le_rfl (h.ext.mul_mem le_rfl (by omega) (by omega) (by omega)
      (Filtration.mem_one z) hm)

/-- Lemma (gs:lem:powers), (A): `ℓ_k(u) ∈ a^k e_k + Z^{k+1}` for `2 ≤ k ≤ N`, where `a = c_1(u)`,
and `ℓ_k(u) = 0` for `k > N`. -/
theorem lpow_sub_mem (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) {u : (r.table n).Alg}
    (_ : u ∈ (r.table n).parity r.headParity) :
    (∀ k, 2 ≤ k → k ≤ n - 1 → lpow u k - (r.table n).coord 1 u ^ k • (r.table n).vec k ∈
      leftPow K (r.table n).Alg (k + 1)) ∧ ∀ k, n - 1 < k → lpow u k = 0 := by
  have h := adm hn hr
  have hT := r.table_eq n
  clear * - h hT hn
  generalize r.table n = T at hT u ⊢
  subst hT
  exact ⟨fun k hk hkn => h.lpow_sub_mem u hk (by omega), fun k hk => h.lpow_eq_zero u (by omega)⟩

theorem par_one (r : FilName K) : r.par 1 = r.headParity := by
  cases r <;> rfl

/-- Lemma (gs:lem:powers), (B): `ℓ_i(u) ℓ_j(u) = γ(i, j) ℓ_{i+j}(u)`. -/
theorem lpow_mul_lpow (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) {u : (r.table n).Alg}
    (hu : u ∈ (r.table n).parity r.headParity) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    lpow u i * lpow u j = (r.coeff i j : K) • lpow u (i + j) := by
  have h := adm hn hr
  have hT := r.table_eq n
  rw [← par_one] at hu
  generalize r.table n = T at hT u hu ⊢
  subst hT
  exact h.powers u hu i j hi hj

/-- Lemma (gs:lem:powers), (C): `ℓ_k(u)` is homogeneous of parity `k p`; if `c_1(u) = 1`, then
`ℓ_N(u) = e_N`, and `ℓ_{N-1}(u) = e_{N-1}` if `p = 1`. -/
theorem lpow_parity (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) {u : (r.table n).Alg}
    (hu : u ∈ (r.table n).parity r.headParity) :
    (∀ k, 1 ≤ k → lpow u k ∈ (r.table n).parity (k • r.headParity)) ∧
      ((r.table n).coord 1 u = 1 → lpow u (n - 1) = (r.table n).vec (n - 1) ∧
        (r.headParity = 1 → lpow u (n - 2) = (r.table n).vec (n - 2))) := by
  have h := adm hn hr
  have hp : r.headParity = 1 → r.par (n - 1) ≠ r.par (n - 2) := by
    intro hp
    have e : n - 1 = n - 2 + 1 := by omega
    rw [h.par (n - 1), h.par (n - 2), par_one, hp, e, succ_nsmul]
    generalize (n - 2) • (1 : ZMod 2) = x
    revert x
    decide
  have hT := r.table_eq n
  rw [← par_one] at hu hp ⊢
  generalize r.table n = T at hT u hu ⊢
  subst hT
  refine ⟨fun k hk => lpow_mem h.super hu hk, fun ha => ⟨?_, fun h1 => h.lpow_pred hu ha (hp h1)⟩⟩
  rw [h.lpow_top, ha, one_pow, one_smul]

/-- Proposition (gs:prop:diag): for `φ ∈ Aut(Z)`, `a = c_1(φ(e_1))`, `b = c_n(φ(e_n))` we have
`a ≠ 0`, `b ≠ 0`, `c_1(φ(e_n)) = 0` and `φ(e_k) = ℓ_k(φ(e_1)) ∈ a^k e_k + Z^{k+1}` for
`2 ≤ k ≤ N`. -/
theorem aut_diag (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {φ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg} (_ : φ ∈ superAut (r.table n).parity) :
    (r.table n).coord 1 (φ ((r.table n).vec 1)) ≠ 0 ∧
      (r.table n).coord n (φ ((r.table n).vec n)) ≠ 0 ∧
      (r.table n).coord 1 (φ ((r.table n).vec n)) = 0 ∧
      ∀ k, 2 ≤ k → k ≤ n - 1 → φ ((r.table n).vec k) = lpow (φ ((r.table n).vec 1)) k ∧
        φ ((r.table n).vec k) -
          (r.table n).coord 1 (φ ((r.table n).vec 1)) ^ k • (r.table n).vec k ∈
            leftPow K (r.table n).Alg (k + 1) := by
  have h := adm hn hr
  have hT := r.table_eq n
  clear * - h hT hn
  generalize r.table n = T at hT φ ⊢
  subst hT
  have h1 := h.aut_coord φ
  refine ⟨h1.1, h1.2.1, h1.2.2 1 le_rfl (by have := h.four_le; omega), fun k hk hkn => ?_⟩
  have h2 := h.aut_apply_vec φ (by omega : 1 ≤ k) (by omega)
  exact ⟨h2, h2 ▸ h.lpow_sub_mem _ hk (by omega)⟩

/-- Proposition (gs:prop:diag): in the ordered basis `(e_1, e_n, e_2, …, e_N)` the matrix of `φ` is
lower triangular with the diagonal `(a, b, a², …, a^N)`.  The position of `e_k` in this basis is
`Fil.pos n k`. -/
theorem aut_triangular (hn : 5 ≤ n) (hr : r ∈ FilName.list K n)
    {φ : (r.table n).Alg ≃ₐ[K] (r.table n).Alg} (_ : φ ∈ superAut (r.table n).parity) :
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → Fil.pos n i < Fil.pos n j →
      (r.table n).coord i (φ ((r.table n).vec j)) = 0) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → (r.table n).coord k (φ ((r.table n).vec k)) =
        (r.table n).coord 1 (φ ((r.table n).vec 1)) ^ k := by
  have h := adm hn hr
  have hT := r.table_eq n
  clear * - h hT hn
  generalize r.table n = T at hT φ ⊢
  subst hT
  refine ⟨fun i j hi hin hj hjn hij => ?_, fun k hk hkn => h.aut_coord_self φ hk (by omega)⟩
  unfold Fil.pos at hij
  by_cases hj1 : j = 1
  · simp [hj1] at hij
  by_cases hjn' : j = n
  · rw [ite_eq_right hj1, ite_eq_left hjn'] at hij
    split_ifs at hij with h1 h2
    · subst h1 hjn'
      exact (h.aut_coord φ).2.2 1 le_rfl (by have := h.four_le; omega)
    all_goals omega
  · rw [ite_eq_right hj1, ite_eq_right hjn'] at hij
    have hm : φ ((extTable K n r.coeff r.par r.lastParity r.l₁ r.l₂ r.om (r.idx n)).vec j) ∈
        leftPow K _ j := by
      rw [h.aut_apply_vec φ hj (by omega)]
      exact lpow_mem_leftPow _ hj
    refine (h.mem_leftPow_iff (by omega) _).1 hm i hi hin ?_
    split_ifs at hij <;> omega

/-- Proposition (gs:prop:diag): `c_i(φ(e_i)) ≠ 0` for all `i`. -/
theorem aut_diag_ne_zero (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) :
    ∀ φ ∈ superAut (r.table n).parity, ∀ i : Fin n,
      (r.table n).e.repr (φ ((r.table n).e i)) i ≠ 0 := by
  intro φ _ i
  have h := adm hn hr
  have hT := r.table_eq n
  clear * - h hT hn
  generalize r.table n = T at hT φ ⊢
  subst hT
  rw [Table.repr_e, ← Table.vec_succ]
  exact h.aut_coord_ne_zero φ (by omega) (by omega)

/-- Proposition (gs:prop:psi): the coefficient `ω` in `ψ_u(e_n) = e_n - ω a_n e_{N-1}` for
`C^n_{l,ω}`; it is `0` for the other superalgebras, where `ψ_u(e_n) = e_n`. -/
def psiCoeff : FilName K → K
  | .C _ ω => ω
  | _ => 0

/-- Proposition (gs:prop:psi): if `u` is homogeneous of parity `p`, `c_1(u) = 1` and (for
`D^n_{0,1}`) `c_n(u) = 0`, then `ψ_u : e_k ↦ ℓ_k(u)` (`k ≤ N`), `e_n ↦ e_n - ω a_n e_{N-1}` for
`C^n_{l,ω}` and `e_n ↦ e_n` otherwise, is an automorphism of the superalgebra `Z`. -/
theorem exists_psi (hn : 5 ≤ n) (hr : r ∈ FilName.list K n) {u : (r.table n).Alg}
    (hu : u ∈ (r.table n).parity r.headParity) (ha : (r.table n).coord 1 u = 1)
    (hD : r = .D 0 1 → (r.table n).coord n u = 0) :
    ∃ ψ ∈ superAut (r.table n).parity,
      (∀ k, 1 ≤ k → k ≤ n - 1 → ψ ((r.table n).vec k) = lpow u k) ∧
      ψ ((r.table n).vec n) = (r.table n).vec n -
        (psiCoeff r * (r.table n).coord n u) • (r.table n).vec (n - 2) ∧
      ψ ((r.table n).vec 1) = u := by
  have h := adm hn hr
  have hc : r.om * (r.table n).coord n u = psiCoeff r * (r.table n).coord n u := by
    have hq : r.lastParity ≠ r.headParity → (r.table n).coord n u = 0 := by
      intro hq
      have hT := r.table_eq n
      generalize r.table n = T at hT u hu ⊢
      subst hT
      exact h.coord_last_eq_zero hu hq
    cases r with
    | E α => rw [hq (by change (1 : ZMod 2) ≠ 0; decide), mul_zero, mul_zero]
    | A l => rfl
    | B l ω => rw [hq (by change (0 : ZMod 2) ≠ 1; decide), mul_zero, mul_zero]
    | C l ω => rfl
    | D l ω =>
      have := (FilName.D_mem_list.1 hr).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
      rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rfl
      · rw [hD rfl, mul_zero, mul_zero]
  have hD' : r.idx n = n - 2 → r.om * (r.table n).coord n u = 0 := by
    intro hi
    rw [hc]
    cases r with
    | C l ω => simp only [FilName.idx] at hi; omega
    | _ => exact zero_mul _
  rw [← hc]
  have hT := r.table_eq n
  rw [← par_one] at hu
  clear hD hc
  generalize r.table n = T at hT u hu ha hD' ⊢
  subst hT
  obtain ⟨φ, hφ, h1, h2⟩ := h.exists_aut hu ha hD' (ν := 0) fun h => absurd rfl h
  rw [zero_smul, add_zero] at h2
  exact ⟨φ, hφ, fun k hk hkn => h1 k hk (by omega), h2, h1 1 le_rfl (by omega)⟩

end Statements

end SFil

end ZinbielGradings
