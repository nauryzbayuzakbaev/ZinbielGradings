import ZinbielGradings.Filiform.Diagonal
import ZinbielGradings.SuperNull

/-!
# The normal form of a grading of a filiform Zinbiel algebra (Section 3)

Lemma (g:lem:normalF), the diagonal gradings `deg e_k = k x` (`k ≤ n - 1`), `deg e_n = y`
(g:eq:homfil) and their equivalence in terms of the codes of `ZinbielGradings.BasisPartition`.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

namespace Fil

open BasisPartition

variable {K : Type*} [Field K] {n : ℕ} {β γ : K} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

local notation "T" => Fil K n β γ

theorem e_mul_e_mem {x y : G} (h : Compat n β γ x y) (i j : Fin n) :
    (T).e i * (T).e j ∈ Submodule.span K ((T).e '' {k : Fin n |
      deg n x y ((k : ℕ) + 1) = deg n x y ((i : ℕ) + 1) + deg n x y ((j : ℕ) + 1)}) := by
  rw [(T).e.mem_span_image]
  intro k hk
  have hk0 : (T).e.repr ((T).e i * (T).e j) k ≠ 0 := Finsupp.mem_support_iff.1 hk
  have he : ((T).vec ((i : ℕ) + 1) * (T).vec ((j : ℕ) + 1)) k =
      if 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n ∧ 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n then
        extCoeff K n cNF β 0 γ (n - 1) ((i : ℕ) + 1) ((j : ℕ) + 1) ((k : ℕ) + 1) else 0 :=
    Table.ofNat_vec_mul_vec_apply _ _ _ _ _
  rw [Table.repr_e, Table.coord_succ, ← (T).vec_succ, ← (T).vec_succ, he,
    ite_eq_left (by omega)] at hk0
  rw [Set.mem_ofPred_eq]
  have hi := i.isLt
  have hj := j.isLt
  have hkn := k.isLt
  unfold extCoeff chainCoeff at hk0
  split_ifs at hk0 with h1 h2 h3 h4 h5
  · rw [deg_of_lt x y h1.1, deg_of_lt x y h1.2, deg_of_lt x y (by omega), ← h2.1, add_nsmul]
  · exact absurd rfl hk0
  · rw [h3.1, deg_last, h3.2.2, h3.2.1]
    by_cases hn1 : 1 = n
    · omega
    · rw [deg_of_lt x y (by omega), deg_of_lt x y (by omega), one_nsmul]
      exact (h.1 hk0).symm
  · exact absurd rfl hk0
  · rw [h5.1, h5.2.1, deg_last, h5.2.2, deg_of_lt x y (by omega), ← two_nsmul]
    exact (h.2 hk0).symm
  · exact absurd rfl hk0

/-- The diagonal grading with `deg e_k = k x` (`k ≤ n - 1`) and `deg e_n = y` (after
g:eq:homfil). -/
noncomputable def grading (x y : G) (h : Compat n β γ x y) : Grading (T).parity G :=
  Grading.ofBasis (T).e (fun _ => 0) (fun _ => mem_parity_zero _)
    (fun i => deg n x y ((i : ℕ) + 1)) (e_mul_e_mem h)

/-! ### Diagonal gradings and their codes -/

/-- All `e_k` are homogeneous, with `deg e_k = k x` for `k ≤ n - 1` and `deg e_n = y`. -/
def HasDegrees (Γ : Grading (T).parity G) (x y : G) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → (T).vec k ∈ Γ.comp (deg n x y k)

/-- `Γ` is a diagonal grading whose partition of the basis has the code `(d, o)`. -/
def Coded (Γ : Grading (T).parity G) (d : ℕ) (o : Option ℕ) : Prop :=
  ∃ x y, HasDegrees Γ x y ∧ HasCode n x y d o

theorem hasDegrees_grading {x y : G} (h : Compat n β γ x y) :
    HasDegrees (grading x y h) x y := by
  intro k hk hkn
  rw [(T).vec_eq_e hk hkn]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  change deg n x y (k - 1 + 1) = _
  rw [Nat.sub_add_cancel hk]

theorem coded_grading {x y : G} (h : Compat n β γ x y) {d : ℕ} {o : Option ℕ}
    (hc : HasCode n x y d o) : Coded (grading x y h) d o := ⟨x, y, hasDegrees_grading h, hc⟩

/-- (g:eq:homfil): if `e_1` and `e_n` are homogeneous, all `e_k` are. -/
theorem hasDegrees_of_homogeneous [CharZero K] (hn : 4 ≤ n) {Γ : Grading (T).parity G} {x y : G}
    (hx : (T).vec 1 ∈ Γ.comp x) (hy : (T).vec n ∈ Γ.comp y) : HasDegrees Γ x y := by
  intro k hk hkn
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [deg_of_lt x y hkn]
    exact vec_mem_comp hn Γ hx hk hkn
  · rwa [deg_last]

theorem HasDegrees.e_mem {Γ : Grading (T).parity G} {x y : G} (h : HasDegrees Γ x y) (i : Fin n) :
    (T).e i ∈ Γ.comp (deg n x y ((i : ℕ) + 1)) := by
  rw [← (T).vec_succ]
  exact h _ (by omega) (by omega)

/-- The homogeneous subspace of degree `g` is spanned by the `e_k` of degree `g`. -/
theorem HasDegrees.comp_eq {Γ : Grading (T).parity G} {x y : G} (h : HasDegrees Γ x y) {g : G}
    {S : Set ℕ} (hS : ∀ k, 1 ≤ k → k ≤ n → (deg n x y k = g ↔ k ∈ S)) :
    Γ.comp g = Submodule.span K ((T).vec '' S) := by
  rw [Γ.comp_eq_span (T).e _ h.e_mem g]
  ext v
  rw [(T).e.mem_span_image, Table.mem_span_vec_iff]
  constructor
  · intro hv k hk hkn hkS
    by_contra hne
    have : (⟨k - 1, by omega⟩ : Fin n) ∈ ((T).e.repr v).support := by
      rw [Finsupp.mem_support_iff, Table.repr_e]
      simpa only [Nat.sub_add_cancel hk] using hne
    have := hv this
    rw [Set.mem_ofPred_eq] at this
    simp only [Nat.sub_add_cancel hk] at this
    exact hkS ((hS k hk hkn).1 this)
  · intro hv i hi
    have hne := Finsupp.mem_support_iff.1 hi
    rw [Table.repr_e] at hne
    by_contra hcon
    exact hne (hv _ (by omega) (by omega) fun hm =>
      hcon ((hS _ (by omega) (by omega)).2 hm))

theorem HasDegrees.sameComponent_iff {Γ : Grading (T).parity G} {x y : G} (h : HasDegrees Γ x y)
    {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Γ.SameComponent ((T).vec i) ((T).vec j) ↔ deg n x y i = deg n x y j := by
  rw [(T).vec_eq_e hi hin, (T).vec_eq_e hj hjn, Γ.sameComponent_iff (T).e _ h.e_mem]
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]

theorem Coded.sameComponent_iff {Γ : Grading (T).parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Γ.SameComponent ((T).vec i) ((T).vec j) ↔ Rel n d o i j := by
  obtain ⟨x, y, h, hc⟩ := h
  rw [h.sameComponent_iff hi hin hj hjn, hc.deg_eq_iff hi hin hj hjn]

/-- Two diagonal gradings are equivalent iff the codes of their partitions coincide
((g:lem:partition) for the algebras `F_i^n`). -/
theorem Coded.equivalent_iff [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) {Γ : Grading (T).parity G}
    {Γ' : Grading (T).parity H} {d d' : ℕ} {o o' : Option ℕ} (hc : Coded Γ d o)
    (hc' : Coded Γ' d' o') : Γ.Equivalent Γ' ↔ d = d' ∧ o = o' := by
  have hdiag : Γ.IsDiagonal (T).e := by
    obtain ⟨x, y, hx, -⟩ := hc
    exact fun i => ⟨_, hx.e_mem i⟩
  have hdiag' : Γ'.IsDiagonal (T).e := by
    obtain ⟨x, y, hx, -⟩ := hc'
    exact fun i => ⟨_, hx.e_mem i⟩
  rw [Grading.equivalent_iff_same_partition (T).e (aut_diag_ne_zero hn h) Γ Γ' hdiag hdiag']
  have key : ∀ i j : Fin n, (Γ.SameComponent ((T).e i) ((T).e j) ↔
      Γ'.SameComponent ((T).e i) ((T).e j)) ↔
      (Rel n d o ((i : ℕ) + 1) ((j : ℕ) + 1) ↔ Rel n d' o' ((i : ℕ) + 1) ((j : ℕ) + 1)) := by
    intro i j
    rw [← (T).vec_succ, ← (T).vec_succ, hc.sameComponent_iff (by omega) (by omega) (by omega)
      (by omega), hc'.sameComponent_iff (by omega) (by omega) (by omega) (by omega)]
  simp only [key]
  constructor
  · intro hs
    obtain ⟨x, y, -, hx⟩ := hc
    obtain ⟨x', y', -, hx'⟩ := hc'
    refine hx.unique hx' fun i j hi hin hj hjn => ?_
    rw [hx.deg_eq_iff hi hin hj hjn, hx'.deg_eq_iff hi hin hj hjn]
    have := hs ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
    simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using this
  · rintro ⟨rfl, rfl⟩ i j
    exact Iff.rfl

/-! ### The homogeneous subspaces in terms of the code -/

/-- If an element of degree `g` has a nonzero `k`-th coordinate, then `deg e_k = g`. -/
theorem HasDegrees.deg_eq {Γ : Grading (T).parity G} {x y g : G} (h : HasDegrees Γ x y)
    {v : (T).Alg} (hv : v ∈ Γ.comp g) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hvk : (T).coord k v ≠ 0) : deg n x y k = g := by
  rw [h.comp_eq (S := {k | deg n x y k = g}) fun k _ _ => Iff.rfl, Table.mem_span_vec_iff] at hv
  by_contra hne
  exact hvk (hv k hk hkn hne)

/-- If `e_n` is not in the part of `e_r`, this part is `⟨e_r, e_{r+d}, …⟩`. -/
theorem HasDegrees.comp_class {Γ : Grading (T).parity G} {x y g : G} {d r : ℕ} {o : Option ℕ}
    (h : HasDegrees Γ x y) (hc : HasCode n x y d o) (hr : 1 ≤ r) (hrn : r ≤ n - 1)
    (hrd : d ≠ 0 → r ≤ d) (ho : ∀ k ∈ o, r ≠ k) (hg : g = r • x) :
    Γ.comp g = Submodule.span K ((T).vec '' resClass (n - 1) d r) := by
  have hd := hc.d_le
  have hy : r • x ≠ y := by
    intro hy
    obtain ⟨k, hk, hrk⟩ := (hc.last r hr hrn).1 hy
    obtain ⟨hk1, hkn, hkd⟩ := hc.bound k hk
    refine ho k hk ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Nat.modEq_zero_iff.1 hrk
    · exact rep_unique hr (hrd (by omega)) hk1 (hkd (by omega)) hrk
  subst hg
  refine h.comp_eq fun k hk hkn => ?_
  rw [mem_resClass hr hrn hrd (by omega)]
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [deg_of_lt x y hkn, hc.chain k r hk (by omega) hr hrn]
    exact ⟨fun h => ⟨hk, by omega, h⟩, fun h => h.2.2⟩
  · rw [deg_last]
    exact ⟨fun h => absurd h.symm hy, fun h => by omega⟩

/-- The part of `e_n` is `⟨e_r, e_{r+d}, …, e_n⟩` if it contains `e_r`. -/
theorem HasDegrees.comp_class_self {Γ : Grading (T).parity G} {x y g : G} {d r : ℕ}
    (h : HasDegrees Γ x y) (hc : HasCode n x y d (some r)) (hg : g = r • x) :
    Γ.comp g = Submodule.span K ((T).vec '' insert n (resClass (n - 1) d r)) := by
  have hd := hc.d_le
  obtain ⟨hr, hrn, hrd⟩ := hc.bound r rfl
  have hy : r • x = y := (hc.last r hr hrn).2 ⟨r, rfl, Nat.ModEq.refl r⟩
  subst hg
  refine h.comp_eq fun k hk hkn => ?_
  rw [Set.mem_insert_iff, mem_resClass hr hrn hrd (by omega)]
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [deg_of_lt x y hkn, hc.chain k r hk (by omega) hr hrn]
    exact ⟨fun h => Or.inr ⟨hk, by omega, h⟩, fun h => (h.resolve_left hkn.ne).2.2⟩
  · rw [deg_last, hy]
    simp

/-- The part of `e_n` is `⟨e_n⟩` if it contains no `e_k`, `k ≤ n - 1`. -/
theorem HasDegrees.comp_last {Γ : Grading (T).parity G} {x y : G} (h : HasDegrees Γ x y)
    (hy : ∀ k, 1 ≤ k → k < n → k • x ≠ y) : Γ.comp y = Submodule.span K {(T).vec n} := by
  rw [← Set.image_singleton]
  refine h.comp_eq fun k hk hkn => ?_
  rw [Set.mem_singleton_iff]
  rcases hkn.lt_or_eq with hkn | rfl
  · rw [deg_of_lt x y hkn]
    exact ⟨fun h => absurd h (hy k hk hkn), fun h => absurd h hkn.ne⟩
  · simp [deg_last]

theorem HasDegrees.comp_eq_top [Subsingleton G] {Γ : Grading (T).parity G} {x y : G}
    (h : HasDegrees Γ x y) (g : G) : Γ.comp g = ⊤ := by
  rw [h.comp_eq (S := Set.Icc 1 n) fun k hk hkn =>
    ⟨fun _ => ⟨hk, hkn⟩, fun _ => Subsingleton.elim _ _⟩, Table.span_vec_eq_top]

theorem resClass_zero {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) : resClass N 0 r = {r} := by
  ext k
  rw [mem_resClass hr hrN (by simp) (Nat.zero_le _), Nat.modEq_zero_iff, Set.mem_singleton_iff]
  omega

/-! ### Codes of some pairs of degrees -/

theorem chain_of_order {x : G} {d : ℕ} (hx : addOrderOf x = d) (i j : ℕ) :
    i • x = j • x ↔ i ≡ j [MOD d] := by rw [nsmul_eq_nsmul_iff_modEq, hx]

theorem hasCode_some {x y : G} {d k : ℕ} (hd : d ≤ n - 2) (hx : addOrderOf x = d) (hk : 1 ≤ k)
    (hkn : k ≤ n - 1) (hkd : d ≠ 0 → k ≤ d) (hy : y = k • x) : HasCode n x y d (some k) :=
  .of_some hd (fun i j _ _ _ _ => chain_of_order hx i j) hk hkn hkd hy.symm

theorem hasCode_none {x y : G} {d : ℕ} (hd : d ≤ n - 2) (hx : addOrderOf x = d)
    (hy : ∀ i, 1 ≤ i → i ≤ n - 1 → i • x ≠ y) : HasCode n x y d none :=
  .of_none hd (fun i j _ _ _ _ => chain_of_order hx i j) hy

/-- If `x` has the order `n - 1`, then `x, 2x, …, (n-1)x = 0` are distinct. -/
theorem hasCode_order_pred (hn : 2 ≤ n) {x y : G} (hx : addOrderOf x = n - 1) (hy : y = 0) :
    HasCode n x y 0 (some (n - 1)) := by
  refine .of_some (Nat.zero_le _) (fun i j hi hin hj hjn => ?_) (by omega) le_rfl (by simp) ?_
  · rw [chain_of_order hx, Nat.modEq_zero_iff]
    exact ⟨fun h => rep_unique hi hin hj hjn h, fun h => h ▸ Nat.ModEq.refl _⟩
  · rw [hy, ← hx, addOrderOf_nsmul_eq_zero]

/-- If `1 ≤ d` and `i x = j x ↔ i ≡ j (mod d)` for `1 ≤ i, j ≤ n - 1`, then `x` has the order
`d`. -/
theorem order_of_hasCode {x y : G} {d : ℕ} {o : Option ℕ} (h : HasCode n x y d o) (hd : 1 ≤ d) :
    addOrderOf x = d := by
  have hdn := h.d_le
  have h0 : d • x = 0 := by
    have := (h.chain 1 (1 + d) le_rfl (by omega) (by omega) (by omega)).2 (by simp [Nat.ModEq])
    rw [add_nsmul] at this
    exact (left_eq_add.1 this)
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hpos := Nat.pos_of_dvd_of_pos hdvd (by omega)
  refine le_antisymm hle (Nat.le_of_dvd hpos ?_)
  have := (h.chain 1 (1 + addOrderOf x) le_rfl (by omega) (by omega) (by omega)).1
    (by rw [add_nsmul, addOrderOf_nsmul_eq_zero, add_zero])
  simpa using (Nat.modEq_iff_dvd' (by omega)).1 this

theorem double_ne (hn : Even n) (hn0 : 1 ≤ n) {z : G} {d : ℕ} (hz : addOrderOf z = 2 * d) (i : ℕ) :
    i • 2 • z ≠ (n - 1) • z := by
  intro h
  rw [← mul_nsmul, chain_of_order hz] at h
  have := h.of_dvd (Dvd.intro d rfl)
  obtain ⟨q, rfl⟩ := hn
  unfold Nat.ModEq at this
  omega

/-- The code of `(2z, (n-1)z)` for even `n` and `z` of order `2d`. -/
theorem hasCode_double (hn : Even n) (hn0 : 1 ≤ n) {z x y : G} {d : ℕ} (hd : d ≤ n - 2)
    (hz : addOrderOf z = 2 * d) (hx : x = 2 • z) (hy : y = (n - 1) • z) :
    HasCode n x y d none := by
  subst hx hy
  refine .of_none hd (fun i j _ _ _ _ => ?_) fun i _ _ => double_ne hn hn0 hz i
  rw [← mul_nsmul, ← mul_nsmul, chain_of_order hz, Nat.ModEq.mul_left_cancel_iff' two_ne_zero]

/-- The code of `(x, m x)` depends only on the chain `x, 2x, …`. -/
theorem hasCode_transfer {x : G} {x' : H} {d m : ℕ} {o : Option ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 1)
    (h : HasCode n x (m • x) d o) (hx' : addOrderOf x' = d) : HasCode n x' (m • x') d o := by
  refine ⟨h.d_le, fun i j _ _ _ _ => chain_of_order hx' i j, fun i hi hin => ?_, h.bound⟩
  rw [← h.last i hi hin, h.chain i m hi hin hm hmn, chain_of_order hx']

/-! ### Eigenspace decompositions -/

theorem eig_eq (n : ℕ) (a b : Kˣ) (k : ℕ) :
    eig n (a : K) (b : K) k =
      ((deg n (Additive.ofMul a) (Additive.ofMul b) k).toMul : Kˣ) := by
  unfold eig deg
  split_ifs
  · rfl
  · rw [toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val]

theorem eig_eq_iff (a b : Kˣ) (i j : ℕ) : eig n (a : K) (b : K) i = eig n (a : K) (b : K) j ↔
    deg n (Additive.ofMul a) (Additive.ofMul b) i =
      deg n (Additive.ofMul a) (Additive.ofMul b) j := by
  rw [eig_eq, eig_eq, Units.val_inj]
  exact Additive.toMul.injective.eq_iff

/-- The homogeneous subspaces are the eigenspaces of `t_{a,b}` iff both partitions of the basis
coincide. -/
theorem HasDegrees.isEigenDecomposition_iff {Γ : Grading (T).parity G} {x y : G}
    (h : HasDegrees Γ x y) {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : Kˣ}
    (hφ : IsDiag φ (a : K) (b : K)) : Γ.IsEigenDecomposition {φ} ↔
      ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → (deg n x y i = deg n x y j ↔
        deg n (Additive.ofMul a) (Additive.ofMul b) i =
          deg n (Additive.ofMul a) (Additive.ofMul b) j) := by
  rw [Γ.isEigenDecomposition_iff (T).e _ h.e_mem
    (c := fun _ i => eig n (a : K) (b : K) ((i : ℕ) + 1)) ?_]
  · simp only [Set.mem_singleton_iff, forall_eq, eig_eq_iff]
    constructor
    · intro h i j hi hin hj hjn
      have := h ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
      simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using this
    · intro h i j
      exact h _ _ (by omega) (by omega) (by omega) (by omega)
  · rintro q rfl i
    rw [← (T).vec_succ]
    exact hφ.apply_vec (by omega) (by omega)

theorem Coded.isEigenDecomposition {Γ : Grading (T).parity G} {d : ℕ} {o : Option ℕ}
    (h : Coded Γ d o) {φ : (T).Alg ≃ₐ[K] (T).Alg} {a b : Kˣ} (hφ : IsDiag φ (a : K) (b : K))
    (hab : HasCode n (Additive.ofMul a) (Additive.ofMul b) d o) :
    Γ.IsEigenDecomposition {φ} := by
  obtain ⟨x, y, h, hc⟩ := h
  refine (h.isEigenDecomposition_iff hφ).2 fun i j hi hin hj hjn => ?_
  rw [hc.deg_eq_iff hi hin hj hjn, hab.deg_eq_iff hi hin hj hjn]

theorem isCyclic_of_isEigenDecomposition {Γ : Grading (T).parity G} {φ : (T).Alg ≃ₐ[K] (T).Alg}
    (h : Γ.IsEigenDecomposition {φ}) : Γ.IsCyclic :=
  ⟨φ, by rw [superAut_eq_top]; trivial, h⟩

/-- A unit of every order (`0` stands for infinite order). -/
theorem exists_addOrderOf (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (d : ℕ) :
    ∃ a : Kˣ, addOrderOf (Additive.ofMul a) = d := by
  obtain ⟨a, ha⟩ := NFs.exists_isPrimitiveRoot (K := K) d
  refine ⟨a, ?_⟩
  rw [addOrderOf_ofMul_eq_orderOf, ← orderOf_units, ← ha.eq_orderOf]

/-- Lemma (g:lem:normalF): for every grading `Γ` of `F_i^n` there are `φ ∈ Aut(F_i^n)` and
`x, y ∈ G` with `φ(e_k) ∈ A_{kx}` (`k ≤ n - 1`) and `φ(e_n) ∈ A_y`; hence `Γ` is equivalent,
even isomorphic, to the diagonal grading `φ⁻¹(Γ)`, in which `deg e_k = kx` (`k ≤ n - 1`) and
`deg e_n = y`. -/
theorem exists_normal_form [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (Γ : Grading (T).parity G) :
    ∃ (φ : (T).Alg ≃ₐ[K] (T).Alg) (hφ : φ ∈ superAut (T).parity) (x y : G),
      (∀ k, 1 ≤ k → k ≤ n - 1 → φ ((T).vec k) ∈ Γ.comp (k • x)) ∧ φ ((T).vec n) ∈ Γ.comp y ∧
      Γ.Equivalent (Γ.pullback φ hφ) ∧ Γ.Isomorphic (Γ.pullback φ hφ) ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → (T).vec k ∈ (Γ.pullback φ hφ).comp (k • x)) ∧
      (T).vec n ∈ (Γ.pullback φ hφ).comp y := by
  have hγβ : γ = 0 ∨ β = 0 := by rcases h with h | h | h <;> simp [h]
  have hWg : IsGradedSubspace Γ.comp (W K n β γ) := by
    rcases hγβ with hγ | hβ
    · rw [← rightAnnihilator_eq hn hγ]
      exact Γ.isGrading.isGradedSubspace_rightAnnihilator
    · rw [← center_eq hn hβ]
      exact Γ.isGrading.isGradedSubspace_center
  obtain ⟨y, hyW, hyb⟩ := Γ.isGrading.exists_component_ne_zero hWg ((T).coord n) last_mem_W
    (by rw [Table.coord_vec, ite_eq_left ⟨by omega, le_rfl, rfl⟩]; exact one_ne_zero)
  have hyy := Γ.isGrading.component_mem y ((T).vec n)
  generalize Γ.isGrading.component y ((T).vec n) = y' at hyW hyb hyy
  have hVg : IsGradedSubspace Γ.comp (leftTransporter (K := K) {y'} (⊥ : Submodule K (T).Alg)) :=
    Γ.isGrading.isGradedSubspace_leftTransporter (by rintro s rfl; exact ⟨y, hyy⟩)
      (by simp [IsGradedSubspace])
  have h1V : (T).vec 1 ∈ leftTransporter (K := K) {y'} (⊥ : Submodule K (T).Alg) := by
    rintro s rfl
    rw [Submodule.mem_bot, mul_of_mem_W hn _ hyW, Table.coord_vec, ite_eq_right (by omega),
      mul_zero, zero_mul, zero_smul]
  obtain ⟨x, hxV, hxa⟩ := Γ.isGrading.exists_component_ne_zero hVg ((T).coord 1) h1V
    (by rw [Table.coord_vec, ite_eq_left ⟨le_rfl, by omega, rfl⟩]; exact one_ne_zero)
  have hxx := Γ.isGrading.component_mem x ((T).vec 1)
  generalize Γ.isGrading.component x ((T).vec 1) = x' at hxV hxa hxx
  have hxn : γ * (T).coord n x' = 0 := by
    have := (Submodule.mem_bot K).1 (hxV y' rfl)
    rw [mul_of_mem_W hn _ hyW, smul_eq_zero] at this
    exact (mul_eq_zero.1 (this.resolve_right (vec_ne_zero (by omega) (by omega)))).resolve_right hyb
  set a := (T).coord 1 x'
  set b := (T).coord n y'
  obtain ⟨s, t, hs, ht, h2, h3⟩ : ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧
      t * b * (β * (s * a)) = β * (s * a) ^ (n - 1) ∧
      γ * (t * b) * (t * b) = γ * (s * a) ^ (n - 1) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp⟩
    · refine ⟨1, a ^ (n - 2) / b, one_ne_zero, div_ne_zero (pow_ne_zero _ hxa) hyb, ?_, by simp⟩
      rw [div_mul_cancel₀ _ hyb, show n - 1 = n - 2 + 1 by omega, pow_succ, one_mul, one_mul,
        one_mul]
    · refine ⟨a, a ^ (n - 1) / b, hxa, div_ne_zero (pow_ne_zero _ hxa) hyb, by simp, ?_⟩
      rw [div_mul_cancel₀ _ hyb, mul_pow, one_mul, one_mul]
  have e1 : (T).coord 1 (s • x') = s * a := by rw [map_smul, smul_eq_mul]
  have e2 : (T).coord n (t • y') = t * b := by rw [map_smul, smul_eq_mul]
  have e3 : γ * (T).coord n (s • x') = 0 := by
    rw [map_smul, smul_eq_mul, mul_left_comm, hxn, mul_zero]
  obtain ⟨φ, hφ, hφk, hφn⟩ := exists_aut (β := β) (γ := γ) hn (u := s • x') (y := t • y')
    (by rw [e1]; exact mul_ne_zero hs hxa) (Submodule.smul_mem _ _ hyW)
    (by rw [e2]; exact mul_ne_zero ht hyb) (by rw [e3, zero_mul])
    (by rw [e1, e2, e3, add_zero]; exact h2) (by rw [e1, e2]; exact h3)
  have hk : ∀ k, 1 ≤ k → k ≤ n - 1 → φ ((T).vec k) ∈ Γ.comp (k • x) := fun k hk hkn => by
    rw [hφk k hk (by omega)]
    exact fpow_mem Γ (Submodule.smul_mem _ _ hxx) hk
  have hl : φ ((T).vec n) ∈ Γ.comp y := by
    rw [hφn]
    exact Submodule.smul_mem _ _ hyy
  exact ⟨φ, hφ, x, y, hk, hl, Γ.equivalent_pullback φ hφ, Γ.isomorphic_pullback φ hφ, hk, hl⟩

/-- Every grading of `F_i^n` is equivalent to a grading with homogeneous `e_1` and `e_n`. -/
theorem exists_homogeneous [CharZero K] (hn : 4 ≤ n) (h : IsF β γ) (Γ : Grading (T).parity G) :
    ∃ (Γ' : Grading (T).parity G) (x y : G), Γ.Equivalent Γ' ∧ (T).vec 1 ∈ Γ'.comp x ∧
      (T).vec n ∈ Γ'.comp y := by
  obtain ⟨φ, hφ, x, y, -, -, hΓ, -, h1, h2⟩ := exists_normal_form hn h Γ
  exact ⟨_, x, y, hΓ, one_nsmul x ▸ h1 1 le_rfl (by omega), h2⟩

end Fil

end ZinbielGradings
