import ZinbielGradings.Filiform.F1
import ZinbielGradings.Filiform.F2
import ZinbielGradings.Filiform.F3

/-!
# The gradings of `F_1^5`, `F_2^5`, `F_3^5` (Section 3)

Example (g:ex:n5F): the partitions of the basis given by the gradings of the lists for `n = 5`, and
the number of classes.
-/

open Module

set_option linter.unusedSectionVars false

namespace ZinbielGradings

open BasisPartition

variable {K : Type*} [Field K]

/-- The partitions of the basis of `F_1^5` listed in (g:ex:n5F). -/
def F1.parts : F1.Index 5 → List (List ℕ)
  | .A d => (![[[1], [2], [3], [4], [5]], [[1, 2, 3, 4], [5]], [[1, 3], [2, 4], [5]],
      [[1, 4], [2], [3], [5]]] : Fin 4 → List (List ℕ)) d
  | .B k => (![[[1, 5], [2], [3], [4]], [[1], [2, 5], [3], [4]], [[1], [2], [3, 5], [4]],
      [[1], [2], [3], [4, 5]]] : Fin 4 → List (List ℕ)) k
  | .C ⟨0, _⟩ _ => [[1, 2, 3, 4, 5]]
  | .C ⟨1, _⟩ k => (![[[1, 3, 5], [2, 4]], [[1, 3], [2, 4, 5]]] : Fin 2 → List (List ℕ)) k
  | .C ⟨2, _⟩ k => (![[[1, 4, 5], [2], [3]], [[1, 4], [2, 5], [3]], [[1, 4], [2], [3, 5]]] :
      Fin 3 → List (List ℕ)) k

/-- The partitions of the basis of `F_2^5` listed in (g:ex:n5F): `A`, `B_1`, `B_2`, `B_3`. -/
def F2.parts : Fin 4 → List (List ℕ) :=
  ![[[1], [2], [3, 5], [4]], [[1, 2, 3, 4, 5]], [[1, 3, 5], [2, 4]], [[1, 4], [2], [3, 5]]]

/-- The partitions of the basis of `F_3^5` listed in (g:ex:n5F). -/
def F3.parts : F3.Index 5 → List (List ℕ)
  | .Aeven _ _ => []
  | .Aodd _ d => (![[[1], [2], [3], [4], [5]], [[1, 2, 3, 4], [5]], [[1, 3], [2, 4], [5]],
      [[1, 4], [2], [3], [5]]] : Fin 4 → List (List ℕ)) d
  | .B ⟨0, _⟩ _ _ => [[1, 2, 3, 4, 5]]
  | .B ⟨1, _⟩ k _ => (![[[1, 3, 5], [2, 4]], [[1, 3], [2, 4, 5]]] : Fin 2 → List (List ℕ)) k
  | .B ⟨2, _⟩ _ _ => [[1, 4], [2, 5], [3]]
  | .C => [[1], [2], [3], [4, 5]]
  | .D _ => [[1], [2, 5], [3], [4]]

/-- Example (g:ex:n5F): the gradings of `F_1^5` split the basis as listed. -/
theorem F1.example_five (i : F1.Index 5) {a b : ℕ} (ha : 1 ≤ a) (ha5 : a ≤ 5) (hb : 1 ≤ b)
    (hb5 : b ≤ 5) : (i.grading K).SameComponent ((F1 K 5).vec a) ((F1 K 5).vec b) ↔
      ∃ B ∈ F1.parts i, a ∈ B ∧ b ∈ B := by
  refine (Fil.Coded.sameComponent_iff (i.coded (K := K)) ha ha5 hb hb5).trans ?_
  have ha' := Finset.mem_Icc.2 ⟨ha, ha5⟩
  have hb' := Finset.mem_Icc.2 ⟨hb, hb5⟩
  rcases i with d | k | ⟨d, k⟩
  · have : ∀ d : Fin 4, ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5, Rel 5 d none a b ↔
        ∃ B ∈ F1.parts (.A d), a ∈ B ∧ b ∈ B := by decide
    exact this d a ha' b hb'
  · have : ∀ k : Fin 4, ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5,
        Rel 5 0 (some ((k : ℕ) + 1)) a b ↔ ∃ B ∈ F1.parts (.B k), a ∈ B ∧ b ∈ B := by decide
    exact this k a ha' b hb'
  · have : ∀ d : Fin 3, ∀ k : Fin ((d : ℕ) + 1), ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5,
        Rel 5 ((d : ℕ) + 1) (some ((k : ℕ) + 1)) a b ↔
          ∃ B ∈ F1.parts (.C d k), a ∈ B ∧ b ∈ B := by decide
    exact this d k a ha' b hb'

/-- Example (g:ex:n5F): the gradings of `F_2^5` split the basis as listed. -/
theorem F2.example_five (d : Fin 4) {a b : ℕ} (ha : 1 ≤ a) (ha5 : a ≤ 5) (hb : 1 ≤ b)
    (hb5 : b ≤ 5) : (F2.grading K (n := 5) (by norm_num) d).SameComponent ((F2 K 5).vec a)
      ((F2 K 5).vec b) ↔ ∃ B ∈ F2.parts d, a ∈ B ∧ b ∈ B := by
  refine (Fil.Coded.sameComponent_iff (F2.coded_grading (K := K) (by norm_num)
    (by omega : (d : ℕ) ≤ 5 - 2)) ha ha5 hb hb5).trans ?_
  have : ∀ d : Fin 4, ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5, Rel 5 d (F2.code 5 d) a b ↔
      ∃ B ∈ F2.parts d, a ∈ B ∧ b ∈ B := by decide
  exact this d a (Finset.mem_Icc.2 ⟨ha, ha5⟩) b (Finset.mem_Icc.2 ⟨hb, hb5⟩)

/-- Example (g:ex:n5F): the gradings of `F_3^5` split the basis as listed. -/
theorem F3.example_five (i : F3.Index 5) {a b : ℕ} (ha : 1 ≤ a) (ha5 : a ≤ 5) (hb : 1 ≤ b)
    (hb5 : b ≤ 5) : (i.grading K).SameComponent ((F3 K 5).vec a) ((F3 K 5).vec b) ↔
      ∃ B ∈ F3.parts i, a ∈ B ∧ b ∈ B := by
  refine (Fil.Coded.sameComponent_iff (i.coded K (by norm_num)) ha ha5 hb hb5).trans ?_
  have ha' := Finset.mem_Icc.2 ⟨ha, ha5⟩
  have hb' := Finset.mem_Icc.2 ⟨hb, hb5⟩
  rcases i with ⟨hn, d⟩ | ⟨hn, d⟩ | ⟨d, k, h⟩ | _ | hn
  · exact absurd hn (by decide)
  · have : ∀ (hn : Odd 5) (d : Fin 4), ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5,
        Rel 5 d none a b ↔ ∃ B ∈ F3.parts (.Aodd hn d), a ∈ B ∧ b ∈ B := by decide
    exact this hn d a ha' b hb'
  · have : ∀ (d : Fin 3) (k : Fin ((d : ℕ) + 1)) (h : 2 * ((k : ℕ) + 1) ≡ 4 [MOD (d : ℕ) + 1]),
        ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5,
          Rel 5 ((d : ℕ) + 1) (some ((k : ℕ) + 1)) a b ↔
            ∃ B ∈ F3.parts (.B d k h), a ∈ B ∧ b ∈ B := by decide
    exact this d k h a ha' b hb'
  · have : ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5, Rel 5 0 (some 4) a b ↔
        ∃ B ∈ F3.parts .C, a ∈ B ∧ b ∈ B := by decide
    exact this a ha' b hb'
  · have : ∀ hn : Odd 5, ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5,
        Rel 5 0 (some 2) a b ↔ ∃ B ∈ F3.parts (.D hn), a ∈ B ∧ b ∈ B := by decide
    exact this hn a ha' b hb'

/-- Example (g:ex:n5F): there are `14`, `4` and `10` classes. -/
theorem card_example_five : Nat.card (F1.Index 5) = 14 ∧ Nat.card (Fin (5 - 1)) = 4 ∧
    Nat.card (F3.Index 5) = 10 := by
  refine ⟨?_, by simp, F3.card_index_odd (m := 2) le_rfl⟩
  rw [F1.card_index (by norm_num)]

end ZinbielGradings
