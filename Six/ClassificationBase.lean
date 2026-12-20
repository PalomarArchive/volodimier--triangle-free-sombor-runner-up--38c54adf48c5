module
public import Six.Criteria
public import Six.Structure
public import Six.StructureSeven
public import Six.Reduce
public import Six.ReduceCycle

/-!
For any nonwinner, either one of the two sharp comparisons holds,
or the graph is non-bipartite on four or five vertices. The order
seven estimates enter only for k ≤ 4.
-/

@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

instance moveDec (n k : ℕ) : Decidable (moveWins n k) := by
  unfold moveWins
  infer_instance

variable {n k : ℕ}

def Compared (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) : Prop :=
  f G k ≤ f H k ∧ (f G k = f H k ↔ Nonempty (G ≃g H))

variable {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem f_of_iso (e : Nonempty (G ≃g H)) (k : ℕ) : f G k = f H k := by
  rw [f, f, score_iso e.some]

theorem Compared.of_iso (e : Nonempty (G ≃g H)) : Compared G H k :=
  ⟨(f_of_iso e k).le, fun _ => e, fun e => f_of_iso e k⟩

theorem Compared.of_lt (h : f G k < f H k) : Compared G H k :=
  ⟨h.le, fun e => (h.ne e).elim, fun e => f_of_iso e k⟩

theorem Compared.of_step {J : SimpleGraph (Fin n)} [DecidableRel J.Adj]
    (h : Compared G J k) (lt : f J k < f H k) : Compared G H k :=
  Compared.of_lt (h.1.trans_lt lt)

theorem graph_alternatives (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1)
    (hit : Criteria k c d x y)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hne : ¬Nonempty (G ≃g turanGraph n 2)) :
    Compared G (multi d) k ∨ Compared G (cut c x y) k ∨ (n ≤ 5 ∧ ¬ Bicol G) := by
  have tight {t : ℝ} (h : (n:ℝ)*(f (multi c) k - f (multi d) k) < t)
      (hg : t ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k)) : Compared G (multi d) k := by
    rw [f_of_iso (balanced_iso hc)] at h
    have hu := lt_of_mul_lt_mul_left (h.trans_le hg) (Nat.cast_nonneg n)
    exact Compared.of_lt (by linarith only [hu])
  rcases reduction G hn hk hkn hG with hb | ⟨hnb, h⟩ | h
  · rcases near_parts hn hk hkn hc hd x y hx hy G hne hb with hl | hr
    · exact .inl hl
    · exact .inr (.inl hr)
  · by_cases hsmall : n ≤ 5
    · exact .inr (.inr ⟨hsmall, hnb⟩)
    left
    by_cases hseven : n = 7 ∧ k ≤ 4
    · obtain ⟨rfl, h4⟩ := hseven
      have hl := hit.seven rfl h4
      obtain ⟨h₂, h₃, h₄⟩ := nonbip_seven_small G hG hnb
      apply Compared.of_lt
      interval_cases k
      · exact h₂.trans hl
      · exact h₃.trans hl
      · exact h₄.trans hl
    · exact tight (hit.oddCycle (by omega) (by omega)) h
  · exact .inl (tight hit.far h)

end Six
