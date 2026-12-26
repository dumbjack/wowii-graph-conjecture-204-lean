/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

private def counterAdjBool (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a < 3 && (b == 3 || b == 4)) ||
  (a == 0 && (b == 5 || b == 6)) ||
  (a == 1 && (b == 5 || b == 7)) ||
  (a == 2 && (b == 6 || b == 7))

private def counterGraph : SimpleGraph (Fin 8) where
  Adj u v := counterAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdjBool u v = true))

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 8, counterGraph.Reachable w 0 := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact (Adj.reachable (by decide : counterGraph.Adj 1 3)).trans
        (Adj.reachable (by decide : counterGraph.Adj 3 0))
    · exact (Adj.reachable (by decide : counterGraph.Adj 2 3)).trans
        (Adj.reachable (by decide : counterGraph.Adj 3 0))
    · exact Adj.reachable (by decide : counterGraph.Adj 3 0)
    · exact Adj.reachable (by decide : counterGraph.Adj 4 0)
    · exact Adj.reachable (by decide : counterGraph.Adj 5 0)
    · exact Adj.reachable (by decide : counterGraph.Adj 6 0)
    · exact (Adj.reachable (by decide : counterGraph.Adj 7 1)).trans
        ((Adj.reachable (by decide : counterGraph.Adj 1 3)).trans
          (Adj.reachable (by decide : counterGraph.Adj 3 0)))
  exact (h0 u).trans (h0 v).symm

private lemma degreeSequence_compl :
    degreeSequence counterGraphᶜ = [3, 3, 3, 4, 4, 5, 5, 5] := by
  unfold SimpleGraph.degreeSequence
  have hval : (Finset.univ.val.map fun v : Fin 8 => counterGraphᶜ.degree v) =
      ({3, 3, 3, 4, 4, 5, 5, 5} : Multiset ℕ) := by
    decide
  rw [hval]
  have hsorted : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).Pairwise (· ≤ ·) := by decide
  have hperm : (({3, 3, 3, 4, 4, 5, 5, 5} : Multiset ℕ).sort (· ≤ ·)).Perm
      [3, 3, 3, 4, 4, 5, 5, 5] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted

private lemma six_cycle_indContained : (cycleGraph 6).IsIndContained counterGraph := by
  let f : Fin 6 → Fin 8
    | 0 => 0
    | 1 => 5
    | 2 => 1
    | 3 => 7
    | 4 => 2
    | 5 => 6
  refine ⟨⟨⟨f, by decide⟩, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

private lemma indCycle_bddAbove :
    BddAbove {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained counterGraph} := by
  refine ⟨8, ?_⟩
  rintro k ⟨_, ⟨e⟩⟩
  have hcard := Fintype.card_le_of_injective e.toFun e.injective
  simpa using hcard

private lemma six_le_sSup_indCycle :
    6 ≤ sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained counterGraph} :=
  le_csSup indCycle_bddAbove ⟨by norm_num, six_cycle_indContained⟩

private def isLeft (v : Fin 8) : Bool := decide (v.val < 3)

private lemma adj_flip {u v : Fin 8} (h : counterGraph.Adj u v) : isLeft u ≠ isLeft v := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma walk_countP_bound :
    ∀ {u v : Fin 8} (p : counterGraph.Walk u v),
      if isLeft u then p.support.countP (fun x => !isLeft x) ≤ p.support.countP isLeft
      else p.support.countP (fun x => !isLeft x) ≤ p.support.countP isLeft + 1
  | u, _, .nil => by
    cases h : isLeft u <;> simp [h]
  | u, _, @Walk.cons _ _ _ w _ hadj q => by
    have ih := walk_countP_bound q
    have hflip := adj_flip hadj
    cases hu : isLeft u <;> cases hw : isLeft w <;> simp_all

private lemma no_hamiltonian_path :
    ¬ ∃ a b : Fin 8, ∃ p : counterGraph.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hperm : p.support.Perm (List.finRange 8) := by
    rw [List.perm_iff_count]
    intro v
    rw [hp v, List.count_finRange]
  have hL : p.support.countP isLeft = 3 := by
    rw [hperm.countP_eq]
    decide
  have hR : p.support.countP (fun x => !isLeft x) = 5 := by
    rw [hperm.countP_eq]
    decide
  have hb := walk_countP_bound p
  cases ha : isLeft a <;> simp [ha, hL, hR] at hb

/--
WOWII Conjecture 204 claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian
path if
$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$
where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the number of vertices of a largest induced cycle and
$\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement.

The claim is false.
-/
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  have h := hall (Fin 8) counterGraph counterGraph_connected (by decide)
  have hcond :
      let d := degreeSequence counterGraphᶜ
      let n := Fintype.card (Fin 8)
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained counterGraph} : ℕ) := by
    dsimp only
    rw [degreeSequence_compl]
    have hnotodd : ¬ Odd (Fintype.card (Fin 8)) := by decide
    rw [ite_eq_right_iff.mpr (fun ho => False.elim (hnotodd ho))]
    have h6 : (6 : ℝ) ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained counterGraph} : ℕ) := by
      exact_mod_cast six_le_sSup_indCycle
    have hmed : (([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (Fintype.card (Fin 8) / 2 - 1) 0 : ℝ) = 4 ∧
        (([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (Fintype.card (Fin 8) / 2) 0 : ℝ) = 4 := by
      norm_num
    linarith
  exact no_hamiltonian_path (h hcond)

end WrittenOnTheWallII.GraphConjecture204
