module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The runner-up problem for connected Sombor sums on triangle-free graphs

Take all simple triangle-free graphs on n vertices, including disconnected
graphs. For 2 ≤ k ≤ n add the Euclidean norms of the full-graph degrees
on every connected induced k-element subset, counted once each. Exclude
all relabellings of the balanced complete bipartite graph.

For every even order from four onward, move a vertex between the two
parts and keep all cross edges. This construction also works at odd
orders by moving from the smaller part to the larger one for small k.
For larger k erase one edge from the balanced graph instead. At odd
orders 5–9, 11–19, 21–51, and 53 or more the first deletion sizes are
5, 6, 7, and 8 respectively. At (5,4) the pentagon is the exception.
Every case is unique up to relabelling.

The seven proof holes belong to the independent Comparator specification.
The proof modules never import this file.
-/
@[expose] public section
noncomputable section
namespace CS
open Finset SimpleGraph

variable {V : Type} [Fintype V] {r : ℕ}

def part (c : V → Fin r) (i : Fin r) : ℕ := (univ.filter (fun v => c v = i)).card
def multi (c : V → Fin r) : SimpleGraph V where
  Adj v w := c v ≠ c w
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
instance (c : V → Fin r) : DecidableRel (multi c).Adj :=
  fun v w => inferInstanceAs (Decidable (c v ≠ c w))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def sets (k : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard k).filter (fun s => (G.induce (s : Set V)).Connected)
def weight (s : Finset V) : ℝ := Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)
def score (k : ℕ) : ℝ := ∑ s ∈ sets G k, weight G s
end CS

namespace Six
open SimpleGraph CS

def cut {n : ℕ} (c : Fin n → Fin 2) (x y : Fin n) : SimpleGraph (Fin n) :=
  multi c \ edge x y
instance cutDec {n : ℕ} (c : Fin n → Fin 2) (x y : Fin n) : DecidableRel (cut c x y).Adj := by
  unfold cut
  infer_instance

/-- All eligible graphs with the second score have exactly this shape. -/
def IsSecond {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) : Prop :=
  H.CliqueFree 3 ∧ ¬ Nonempty (H ≃g turanGraph n 2) ∧
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ¬ Nonempty (G ≃g turanGraph n 2) →
    score G k ≤ score H k ∧ (score G k = score H k ↔ Nonempty (G ≃g H))

variable {n k : ℕ}

theorem first_place (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hg : G.CliqueFree 3) :
    (turanGraph n 2).CliqueFree 3 ∧ score G k ≤ score (turanGraph n 2) k ∧
      (score G k = score (turanGraph n 2) k ↔ Nonempty (G ≃g turanGraph n 2)) := by
  sorry

theorem witnesses (hn : 4 ≤ n) :
    ∃ (c d : Fin n → Fin 2) (x y : Fin n), part c 0 = n/2 ∧ part d 0 = n/2-1 ∧
      c x = 0 ∧ c y = 1 ∧ Nonempty (multi c ≃g turanGraph n 2) ∧
      (multi d).CliqueFree 3 ∧ ¬ Nonempty (multi d ≃g turanGraph n 2) ∧
      (cut c x y).CliqueFree 3 ∧ ¬ Nonempty (cut c x y ≃g turanGraph n 2) := by
  sorry

theorem move_runner_up (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hex : n ≠ 5 ∨ k ≠ 4)
    (hw : n % 2 = 0 ∨ k ≤ (if n < 11 then 4 else if n < 21 then 5 else if n < 53 then 6 else 7))
    (d : Fin n → Fin 2) (hd : part d 0 = n/2-1) :
    IsSecond (multi d) k := by
  sorry

theorem deletion_runner_up (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (ho : n % 2 = 1)
    (hw : (if n < 11 then 5 else if n < 21 then 6 else if n < 53 then 7 else 8) ≤ k)
    (c : Fin n → Fin 2) (hc : part c 0 = n/2) (x y : Fin n) (hx : c x = 0) (hy : c y = 1) :
    IsSecond (cut c x y) k := by
  sorry

theorem pentagon : IsSecond (cycleGraph 5) 4 := by
  sorry

theorem cutoff_eight (hn : 53 ≤ n) (ho : n%2 = 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (c d : Fin n → Fin 2) (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) :
    (score (cut c x y) k < score (multi d) k ↔ k ≤ 7) ∧
    (score (multi d) k < score (cut c x y) k ↔ 8 ≤ k) := by
  sorry

theorem boundary_51 (c d : Fin 51 → Fin 2) (hc : part c 0 = 25) (hd : part d 0 = 24)
    (x y : Fin 51) (hx : c x = 0) (hy : c y = 1) :
    score (multi d) 7 < score (cut c x y) 7 := by
  sorry

end Six
