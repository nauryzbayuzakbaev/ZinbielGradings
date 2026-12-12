import ZinbielGradings.SuperFil.Iso

/-!
# The classification of filiform Zinbiel superalgebras (Section 5.2)

Theorem (fs:thm:main) and the corollary at the end of Section 5.5.
-/

open Module

namespace ZinbielGradings

/-- Names of the superalgebras of (fs:def:list). -/
inductive FilName (K : Type*) : Type _
  | E (α : K)
  | A (l : K)
  | B (l ω : K)
  | C (l ω : K)
  | D (l ω : K)

namespace FilName

variable (K : Type*) [Field K]

variable {K} in
/-- The superalgebra with a given name. -/
def table (n : ℕ) : FilName K → Table K n
  | E α => famE K n α
  | A l => famA K n l
  | B l ω => famB K n l ω
  | C l ω => famC K n l ω
  | D l ω => famD K n l ω

/-- The list of Theorem (fs:thm:main) for even `n`: seven superalgebras. -/
def listEven : Set (FilName K) := {E 0, E 1, A 0, A 1, D 0 0, D 1 0, D 0 1}

/-- The list of Theorem (fs:thm:main) for odd `n ≥ 7`: ten superalgebras. -/
def listOdd : Set (FilName K) := {E 0, E 1, B 0 0, B 1 0, B 0 1, B 1 1, C 0 0, C 1 0, C 0 1, C 1 1}

/-- The eight separate superalgebras of Theorem (fs:thm:main) for `n = 5`. -/
def listFive : Set (FilName K) := {E 0, E 1, B 0 0, B 0 1, C 0 0, C 1 0, C 0 1, C 1 1}

/-- The list of Theorem (fs:thm:main); for `n = 5` it contains the family `B^5_{1,α}`, `α ∈ K`. -/
def list (n : ℕ) : Set (FilName K) :=
  if Even n then listEven K
  else if n = 5 then listFive K ∪ Set.range (B 1)
  else listOdd K

theorem ncard_listEven : (listEven K).ncard = 7 := by
  rw [listEven]
  repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]

theorem ncard_listOdd : (listOdd K).ncard = 10 := by
  rw [listOdd]
  repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]

theorem ncard_listFive : (listFive K).ncard = 8 ∧ Disjoint (listFive K) (Set.range (B 1)) := by
  constructor
  · rw [listFive]
    repeat rw [Set.ncard_insert_of_notMem (by simp)]
    rw [Set.ncard_singleton]
  · rw [Set.disjoint_right]
    rintro _ ⟨α, rfl⟩
    simp [listFive]

variable {K} in
theorem E_mem_list {n : ℕ} {α : K} : E α ∈ list K n ↔ α ∈ ({0, 1} : Set K) := by
  unfold list
  split_ifs <;> simp [listEven, listOdd, listFive]

variable {K} in
theorem A_mem_list {n : ℕ} {l : K} : A l ∈ list K n ↔ Even n ∧ l ∈ ({0, 1} : Set K) := by
  unfold list
  split_ifs with h h' <;> simp [listEven, listOdd, listFive, h]

variable {K} in
theorem B_mem_list {n : ℕ} {l ω : K} : B l ω ∈ list K n ↔ ¬ Even n ∧
    (n = 5 → (l, ω) ∈ ({(0, 0), (0, 1)} ∪ Set.range fun α : K => ((1 : K), α) : Set (K × K))) ∧
    (n ≠ 5 → (l, ω) ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K))) := by
  unfold list
  split_ifs with h h'
  · simp [listEven, h]
  · have h5 : ¬ Even 5 := by decide
    simp [listFive, h', h5, eq_comm]
  · simp [listOdd, h, h']

variable {K} in
theorem C_mem_list {n : ℕ} {l ω : K} : C l ω ∈ list K n ↔ ¬ Even n ∧
    (l, ω) ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (K × K)) := by
  unfold list
  split_ifs with h h' <;> simp [listEven, listOdd, listFive, h]

variable {K} in
theorem D_mem_list {n : ℕ} {l ω : K} : D l ω ∈ list K n ↔ Even n ∧
    (l, ω) ∈ ({(0, 0), (1, 0), (0, 1)} : Set (K × K)) := by
  unfold list
  split_ifs with h h' <;> simp [listEven, listOdd, listFive, h]

end FilName

variable {K A : Type*} [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  {P : ZMod 2 → Submodule K A} {n : ℕ}

/-- Every filiform Zinbiel superalgebra with a nonzero odd part belongs to one of the families. -/
theorem exists_family [CharZero K] (hn : 5 ≤ n)
    (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) :
    (∃ α, SuperIsomorphic P (famE K n α).parity) ∨
      (Even n ∧ ∃ l, SuperIsomorphic P (famA K n l).parity) ∨
      (Odd n ∧ ∃ l ω, SuperIsomorphic P (famB K n l ω).parity) ∨
      (Odd n ∧ ∃ l ω, SuperIsomorphic P (famC K n l ω).parity) ∨
      (Even n ∧ ∃ l ω, SuperIsomorphic P (famD K n l ω).parity) := by
  rcases hasChain_or hP hA hn hodd with h | h
  · exact Or.inr (lift_A hn hP hA ((hasChain_iff hP 1).1 h))
  · exact Or.inl (lift_B hn hP hA hodd ((hasChain_iff hP 0).1 h))

/-- The superalgebras of the list are pairwise non-isomorphic. -/
theorem eq_of_mem_list [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n) {r t : FilName K}
    (hr : r ∈ FilName.list K n) (ht : t ∈ FilName.list K n)
    (h : SuperIsomorphic (r.table n).parity (t.table n).parity) : r = t := by
  have hrr : SuperIsomorphic (r.table n).parity (r.table n).parity :=
    ⟨AlgEquiv.refl, fun _ _ => Iff.rfl⟩
  cases r with
  | E α =>
    cases t with
    | E β =>
      rw [FilName.E_mem_list] at hr ht
      rw [(famE_representatives hn α).unique ⟨hr, hrr⟩ ⟨ht, h⟩]
    | A l => exact absurd h (fam_disjoint_even hn (FilName.A_mem_list.1 ht).1 α l 0 0).1
    | B l ω =>
      exact absurd h (fam_disjoint_odd hn (Nat.not_even_iff_odd.1 (FilName.B_mem_list.1 ht).1)
        α l ω 0 0).1
    | C l ω =>
      exact absurd h (fam_disjoint_odd hn (Nat.not_even_iff_odd.1 (FilName.C_mem_list.1 ht).1)
        α 0 0 l ω).2.1
    | D l ω => exact absurd h (fam_disjoint_even hn (FilName.D_mem_list.1 ht).1 α 0 l ω).2.1
  | A l =>
    rw [FilName.A_mem_list] at hr
    cases t with
    | E β => exact absurd h.symm (fam_disjoint_even hn hr.1 β l 0 0).1
    | A l' =>
      rw [(famA_representatives hn hr.1 l).unique ⟨hr.2, hrr⟩ ⟨(FilName.A_mem_list.1 ht).2, h⟩]
    | B l' ω => exact absurd hr.1 (FilName.B_mem_list.1 ht).1
    | C l' ω => exact absurd hr.1 (FilName.C_mem_list.1 ht).1
    | D l' ω => exact absurd h (fam_disjoint_even hn hr.1 0 l l' ω).2.2
  | B l ω =>
    rw [FilName.B_mem_list] at hr
    have hp := Nat.not_even_iff_odd.1 hr.1
    cases t with
    | E β => exact absurd h.symm (fam_disjoint_odd hn hp β l ω 0 0).1
    | A l' => exact absurd (FilName.A_mem_list.1 ht).1 hr.1
    | B l' ω' =>
      rw [FilName.B_mem_list] at ht
      have key : (l, ω) = (l', ω') := by
        by_cases h5 : n = 5
        · subst h5
          exact (famB_five_representatives l ω).unique ⟨hr.2.1 rfl, hrr⟩ ⟨ht.2.1 rfl, h⟩
        · have hn7 : 7 ≤ n := by rw [Nat.odd_iff] at hp; omega
          exact (famB_representatives hn7 hp l ω).unique ⟨hr.2.2 h5, hrr⟩ ⟨ht.2.2 h5, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj key
      rfl
    | C l' ω' => exact absurd h (fam_disjoint_odd hn hp 0 l ω l' ω').2.2
    | D l' ω' => exact absurd (FilName.D_mem_list.1 ht).1 hr.1
  | C l ω =>
    rw [FilName.C_mem_list] at hr
    have hp := Nat.not_even_iff_odd.1 hr.1
    cases t with
    | E β => exact absurd h.symm (fam_disjoint_odd hn hp β 0 0 l ω).2.1
    | A l' => exact absurd (FilName.A_mem_list.1 ht).1 hr.1
    | B l' ω' => exact absurd h.symm (fam_disjoint_odd hn hp 0 l' ω' l ω).2.2
    | C l' ω' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((famC_representatives hn hp l ω).unique
        (y₁ := (l, ω)) (y₂ := (l', ω')) ⟨hr.2, hrr⟩ ⟨(FilName.C_mem_list.1 ht).2, h⟩)
      rfl
    | D l' ω' => exact absurd (FilName.D_mem_list.1 ht).1 hr.1
  | D l ω =>
    rw [FilName.D_mem_list] at hr
    cases t with
    | E β => exact absurd h.symm (fam_disjoint_even hn hr.1 β 0 l ω).2.1
    | A l' => exact absurd h.symm (fam_disjoint_even hn hr.1 0 l' l ω).2.2
    | B l' ω' => exact absurd hr.1 (FilName.B_mem_list.1 ht).1
    | C l' ω' => exact absurd hr.1 (FilName.C_mem_list.1 ht).1
    | D l' ω' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((famD_representatives hn hr.1 l ω).unique
        (y₁ := (l, ω)) (y₂ := (l', ω')) ⟨hr.2, hrr⟩ ⟨(FilName.D_mem_list.1 ht).2, h⟩)
      rfl

/-- Theorem (fs:thm:main): every `n`-dimensional filiform Zinbiel superalgebra with a nonzero odd
part, `n ≥ 5`, is isomorphic to exactly one superalgebra of the list. -/
theorem superfiliform_classification [CharZero K] [IsAlgClosed K] (hn : 5 ≤ n)
    (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) :
    ∃! r : FilName K, r ∈ FilName.list K n ∧ SuperIsomorphic P (r.table n).parity := by
  have hex : ∃ r : FilName K, r ∈ FilName.list K n ∧ SuperIsomorphic P (r.table n).parity := by
    rcases exists_family hn hP hA hodd with ⟨α, h⟩ | ⟨hp, l, h⟩ | ⟨hp, l, ω, h⟩ | ⟨hp, l, ω, h⟩ |
      ⟨hp, l, ω, h⟩
    · obtain ⟨β, ⟨h1, h2⟩, -⟩ := famE_representatives hn α
      exact ⟨.E β, FilName.E_mem_list.2 h1, h.trans h2⟩
    · obtain ⟨β, ⟨h1, h2⟩, -⟩ := famA_representatives hn hp l
      exact ⟨.A β, FilName.A_mem_list.2 ⟨hp, h1⟩, h.trans h2⟩
    · by_cases h5 : n = 5
      · subst h5
        obtain ⟨p, ⟨h1, h2⟩, -⟩ := famB_five_representatives l ω
        exact ⟨.B p.1 p.2, FilName.B_mem_list.2 ⟨Nat.not_even_iff_odd.2 hp, fun _ => h1,
          fun h => absurd rfl h⟩, h.trans h2⟩
      · have hn7 : 7 ≤ n := by rw [Nat.odd_iff] at hp; omega
        obtain ⟨p, ⟨h1, h2⟩, -⟩ := famB_representatives hn7 hp l ω
        exact ⟨.B p.1 p.2, FilName.B_mem_list.2 ⟨Nat.not_even_iff_odd.2 hp,
          fun h => absurd h h5, fun _ => h1⟩, h.trans h2⟩
    · obtain ⟨p, ⟨h1, h2⟩, -⟩ := famC_representatives hn hp l ω
      exact ⟨.C p.1 p.2, FilName.C_mem_list.2 ⟨Nat.not_even_iff_odd.2 hp, h1⟩, h.trans h2⟩
    · obtain ⟨p, ⟨h1, h2⟩, -⟩ := famD_representatives hn hp l ω
      exact ⟨.D p.1 p.2, FilName.D_mem_list.2 ⟨hp, h1⟩, h.trans h2⟩
  obtain ⟨r, hr, h⟩ := hex
  exact ⟨r, ⟨hr, h⟩, fun t ht => eq_of_mem_list hn ht.1 hr (ht.2.symm.trans h)⟩

/-- Theorem (fs:thm:main): all superalgebras of the list are filiform Zinbiel superalgebras with a
nonzero odd part. -/
theorem list_isFiliform (hn : 5 ≤ n) {r : FilName K} (hr : r ∈ FilName.list K n) :
    IsZinbielSuperalgebra (r.table n).parity ∧ IsFiliform K (r.table n).Alg n ∧
      (r.table n).parity 1 ≠ ⊥ := by
  cases r with
  | E α =>
    exact ⟨famE_isZinbielSuperalgebra hn α, famE_isFiliform hn α, famE_parity_one_ne_bot hn α⟩
  | A l =>
    exact ⟨famA_isZinbielSuperalgebra hn (FilName.A_mem_list.1 hr).1 l, famA_isFiliform hn l,
      famA_parity_one_ne_bot hn l⟩
  | B l ω =>
    exact ⟨famB_isZinbielSuperalgebra hn
      (Nat.not_even_iff_odd.1 (FilName.B_mem_list.1 hr).1) l ω, famB_isFiliform hn l ω,
      famB_parity_one_ne_bot hn l ω⟩
  | C l ω =>
    exact ⟨famC_isZinbielSuperalgebra hn
      (Nat.not_even_iff_odd.1 (FilName.C_mem_list.1 hr).1) l ω, famC_isFiliform hn l ω,
      famC_parity_one_ne_bot hn l ω⟩
  | D l ω =>
    exact ⟨famD_isZinbielSuperalgebra hn (FilName.D_mem_list.1 hr).1 l ω, famD_isFiliform hn l ω,
      famD_parity_one_ne_bot hn l ω⟩

/-- Corollary after (fs:thm:main): `(dim Z_0, dim Z_1)` is one of `(n-1, 1)`, `(⌈n/2⌉, ⌊n/2⌋)`,
`(⌈n/2⌉ - 1, ⌊n/2⌋ + 1)`. -/
theorem superfiliform_dims [CharZero K] (hn : 5 ≤ n)
    (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) :
    (finrank K (P 0), finrank K (P 1)) ∈
      ({(n - 1, 1), ((n + 1) / 2, n / 2), ((n + 1) / 2 - 1, n / 2 + 1)} : Set (ℕ × ℕ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rcases exists_family hn hP hA hodd with ⟨α, h⟩ | ⟨hp, l, h⟩ | ⟨hp, l, ω, h⟩ | ⟨hp, l, ω, h⟩ |
    ⟨hp, l, ω, h⟩
  · have := famE_finrank hn α
    rw [h.finrank_eq, h.finrank_eq]
    omega
  · have := famA_finrank hn hp l
    rw [Nat.even_iff] at hp
    rw [h.finrank_eq, h.finrank_eq]
    omega
  · have := famB_finrank hn hp l ω
    rw [Nat.odd_iff] at hp
    rw [h.finrank_eq, h.finrank_eq]
    omega
  · have := famC_finrank hn hp l ω
    rw [Nat.odd_iff] at hp
    rw [h.finrank_eq, h.finrank_eq]
    omega
  · have := famD_finrank hn hp l ω
    rw [Nat.even_iff] at hp
    rw [h.finrank_eq, h.finrank_eq]
    omega

/-- Corollary after (fs:thm:main): `Z` is generated by two homogeneous elements. -/
theorem superfiliform_generated [CharZero K] (hn : 5 ≤ n)
    (hP : IsZinbielSuperalgebra P) (hA : IsFiliform K A n) (hodd : P 1 ≠ ⊥) :
    ∃ x y : A, (∃ i, x ∈ P i) ∧ (∃ j, y ∈ P j) ∧ NonUnitalAlgebra.adjoin K {x, y} = ⊤ := by
  have key : ∀ p, HasChain P n p →
      ∃ x y : A, (∃ i, x ∈ P i) ∧ (∃ j, y ∈ P j) ∧ NonUnitalAlgebra.adjoin K {x, y} = ⊤ := by
    rintro p ⟨x, hx, hch⟩
    obtain ⟨q, y, hy, hxy⟩ := Filtration.exists_complement hP hA (by omega)
      (hch 1 le_rfl (by omega))
    obtain ⟨b, hb⟩ := exists_basis_of_chain hA (by omega) hch hxy
    refine ⟨x, y, ⟨p, hx⟩, ⟨q, hy⟩, ?_⟩
    have hxS : x ∈ NonUnitalAlgebra.adjoin K {x, y} :=
      NonUnitalAlgebra.subset_adjoin K (by simp)
    have hyS : y ∈ NonUnitalAlgebra.adjoin K {x, y} :=
      NonUnitalAlgebra.subset_adjoin K (by simp)
    have hl : ∀ k, 1 ≤ k → lpow x k ∈ NonUnitalAlgebra.adjoin K {x, y} := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hxS
      | succ k hk ih =>
        rw [lpow_succ x hk]
        exact mul_mem hxS ih
    have htop : ⊤ ≤ (NonUnitalAlgebra.adjoin K {x, y}).toSubmodule := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hb]
      split_ifs
      · exact hyS
      · exact hl _ (by omega)
    exact eq_top_iff.2 fun z _ => htop (Submodule.mem_top : z ∈ (⊤ : Submodule K A))
  rcases hasChain_or hP hA hn hodd with h | h
  exacts [key 1 h, key 0 h]

/-- The first `n - 1` basis vectors of an extended algebra span the original algebra. -/
theorem ext_embedding (T₀ : Table K (n - 1)) (c : ℕ → ℕ → ℕ) (p : ℕ → ZMod 2) (q : ZMod 2)
    (l₁ l₂ ω : K) (s : ℕ)
    (hm : ∀ i j, 1 ≤ i → 1 ≤ j → T₀.vec i * T₀.vec j = (c i j : K) • T₀.vec (i + j))
    (hp : ∀ i, T₀.par i = p ((i : ℕ) + 1)) :
    ∃ ι : T₀.Alg →ₙₐ[K] (extTable K n c p q l₁ l₂ ω s).Alg, Function.Injective ι ∧
      (∀ i x, ι x ∈ (extTable K n c p q l₁ l₂ ω s).parity i ↔ x ∈ T₀.parity i) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → ι (T₀.vec k) = (extTable K n c p q l₁ l₂ ω s).vec k := by
  set T := extTable K n c p q l₁ l₂ ω s with hT
  let L : T₀.Alg →ₗ[K] T.Alg :=
    { toFun := fun x k => if h : (k : ℕ) < n - 1 then x ⟨k, h⟩ else 0
      map_add' := fun x y => by
        funext k
        change (if h : (k : ℕ) < n - 1 then x ⟨k, h⟩ + y ⟨k, h⟩ else 0) =
          (if h : (k : ℕ) < n - 1 then x ⟨k, h⟩ else 0) +
            (if h : (k : ℕ) < n - 1 then y ⟨k, h⟩ else 0)
        split_ifs
        · rfl
        · rw [add_zero]
      map_smul' := fun a x => by
        funext k
        change (if h : (k : ℕ) < n - 1 then a * x ⟨k, h⟩ else 0) =
          a * (if h : (k : ℕ) < n - 1 then x ⟨k, h⟩ else 0)
        split_ifs
        · rfl
        · rw [mul_zero] }
  have hL : ∀ x (k : Fin n), L x k = if h : (k : ℕ) < n - 1 then x ⟨k, h⟩ else 0 :=
    fun _ _ => rfl
  have hv : ∀ k, 1 ≤ k → L (T₀.vec k) = extE c p q l₁ l₂ ω s k := by
    intro k hk
    funext i
    have := i.isLt
    rw [hL, extE]
    split_ifs with h1 h2 h2
    · rfl
    · exact (congrFun (T₀.vec_eq_zero (Or.inr (by omega))) _)
    · change 0 = if (i : ℕ) + 1 = k then (1 : K) else 0
      rw [ite_eq_right (by omega)]
    · rfl
  have hmul : (LinearMap.mul K T₀.Alg).compr₂ L = (LinearMap.mul K T.Alg).compl₁₂ L L := by
    refine T₀.e.ext fun i => T₀.e.ext fun j => ?_
    change L (T₀.e i * T₀.e j) = L (T₀.e i) * L (T₀.e j)
    rw [← T₀.vec_succ, ← T₀.vec_succ, hm _ _ (by omega) (by omega), map_smul,
      hv _ (by omega), hv _ (by omega), hv _ (by omega)]
    exact (extE_mul _ _ _ _ _ _ _ (by omega) (by omega)).symm
  refine ⟨{ L with
    map_zero' := map_zero L
    map_mul' := fun x y => LinearMap.congr_fun₂ hmul x y }, ?_, fun i x => ?_, fun k hk hkn => ?_⟩
  · intro x y hxy
    funext k
    have hk := k.isLt
    have := congrFun (show L x = L y from hxy) ⟨k, by omega⟩
    rwa [hL, hL, dite_eq_left hk, dite_eq_left hk] at this
  · change L x ∈ T.parity i ↔ _
    have hpar : ∀ k : Fin n, ∀ h : (k : ℕ) < n - 1, T.par k = T₀.par ⟨k, h⟩ := by
      intro k h
      rw [hp]
      exact ite_eq_right (by omega)
    constructor
    · intro h k hk
      have hkn := k.isLt
      have := h ⟨k, by omega⟩ (by rw [hpar _ hkn]; exact hk)
      rwa [hL, dite_eq_left hkn] at this
    · intro h k hk
      rw [hL]
      split_ifs with hkn
      · exact h _ (by rw [← hpar k hkn]; exact hk)
      · rfl
  · exact (hv k hk).trans (ite_eq_left (by omega))

/-- Corollary after (fs:thm:main): `⟨e_1, …, e_{n-1}⟩` is isomorphic to `NF_{n-1}` in `E^n_α`, i.e.
if `dim Z_1 = 1`. -/
theorem exists_NF_embedding (hn : 5 ≤ n) (α : K) :
    ∃ ι : (NF K (n - 1)).Alg →ₙₐ[K] (famE K n α).Alg, Function.Injective ι ∧
      (∀ i x, ι x ∈ (famE K n α).parity i ↔ x ∈ (NF K (n - 1)).parity i) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → ι ((NF K (n - 1)).vec k) = (famE K n α).vec k := by
  exact ext_embedding _ _ _ _ _ _ _ _ (fun i j hi hj => NF_mul K (n - 1) hi hj) fun _ => rfl

/-- Corollary after (fs:thm:main): `⟨e_1, …, e_{n-1}⟩` is isomorphic to `NF^s_{n-1}` in all
other superalgebras of the list. -/
theorem exists_NFs_embedding (hn : 5 ≤ n) {r : FilName K} (hr : ∀ α, r ≠ .E α) :
    ∃ ι : (NFs K (n - 1)).Alg →ₙₐ[K] (r.table n).Alg, Function.Injective ι ∧
      (∀ i x, ι x ∈ (r.table n).parity i ↔ x ∈ (NFs K (n - 1)).parity i) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 → ι ((NFs K (n - 1)).vec k) = (r.table n).vec k := by
  cases r with
  | E α => exact absurd rfl (hr α)
  | A l =>
    exact ext_embedding _ _ _ _ _ _ _ _ (fun i j hi hj => NFs_mul K (n - 1) hi hj) fun _ => rfl
  | B l ω =>
    exact ext_embedding _ _ _ _ _ _ _ _ (fun i j hi hj => NFs_mul K (n - 1) hi hj) fun _ => rfl
  | C l ω =>
    exact ext_embedding _ _ _ _ _ _ _ _ (fun i j hi hj => NFs_mul K (n - 1) hi hj) fun _ => rfl
  | D l ω =>
    exact ext_embedding _ _ _ _ _ _ _ _ (fun i j hi hj => NFs_mul K (n - 1) hi hj) fun _ => rfl

end ZinbielGradings
