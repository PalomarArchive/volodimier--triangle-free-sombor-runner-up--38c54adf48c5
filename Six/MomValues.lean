module
public import Six.MomCenter
public import Six.LossShape

/-!
The degree moments of a complete bipartite graph and the graph with
one crossing edge deleted.
-/
@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n : ℕ} {c : Fin n → Fin 2}

private lemma part_pair (c : Fin n → Fin 2) : part c 0 + part c 1 = n := by
  have h := sum_part c
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
    sum_pair (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin] at h
  exact h

private lemma parts_real {w : ℝ} (hc : (part c 0 : ℝ) = (n:ℝ)/2-w) :
    (part c 1 : ℝ) = (n:ℝ)/2+w := by
  have h : (part c 0 : ℝ) + part c 1 = (n:ℝ) := by exact_mod_cast part_pair c
  linarith

private lemma multi_sum_vals {w : ℝ} (hc : (part c 0 : ℝ) = (n:ℝ)/2-w)
    (F : ℝ → ℝ) :
    (∑ v, F ((multi c).degree v)) =
      ((n:ℝ)/2-w) * F ((n:ℝ)/2+w) + ((n:ℝ)/2+w) * F ((n:ℝ)/2-w) := by
  have h := part_pair c
  have e := sum_multi c (fun j => F j)
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
    sum_pair (by decide : (0 : Fin 2) ≠ 1), Fintype.card_fin,
    show n - part c 0 = part c 1 by omega, show n - part c 1 = part c 0 by omega,
    hc, parts_real hc] at e
  exact e

theorem mom_multi {w : ℝ} (hw : 0 ≤ w) (hc : (part c 0 : ℝ) = (n:ℝ)/2-w) :
    momOne (multi c) = -(n:ℝ)*w^2 ∧
    momTwo (multi c) = (n:ℝ)*w^2*((n:ℝ)^2-3*w^2) ∧
    (∀ v, (n:ℝ)/2-w ≤ (multi c).degree v ∧ ((multi c).degree v:ℝ) ≤ (n:ℝ)/2+w) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold momOne momShift
    rw [multi_sum_vals hc (fun j => j^2 - (n:ℝ)^2/4)]
    ring
  · unfold momTwo momShift
    rw [multi_sum_vals hc (fun j => (j^2 - (n:ℝ)^2/4)^2)]
    ring
  · intro v
    have h := part_pair c
    rw [multi_degree, Fintype.card_fin]
    rcases (show c v = 0 ∨ c v = 1 by generalize c v = i; fin_cases i <;> decide) with hcv | hcv
    · rw [hcv, show n - part c 0 = part c 1 by omega, parts_real hc]
      constructor <;> linarith
    · rw [hcv, show n - part c 1 = part c 0 by omega, hc]
      constructor <;> linarith

private lemma cut_sum_vals (hn : 4 ≤ n) (hc : part c 0 = n/2) (x y : Fin n)
    (hx : c x = 0) (hy : c y = 1) {w : ℝ} (hw : (part c 0 : ℝ) = (n:ℝ)/2-w)
    (F : ℝ → ℝ) :
    (∑ v, F ((cut c x y).degree v)) = (∑ v, F ((multi c).degree v)) +
      (F ((n:ℝ)/2+w-1) - F ((n:ℝ)/2+w)) +
      (F ((n:ℝ)/2-w-1) - F ((n:ℝ)/2-w)) := by
  have hxy : c x ≠ c y := by rw [hx, hy]; decide
  have hnxy := ne_of_apply_ne c hxy
  have h := part_pair c
  have ex : (multi c).degree x = part c 1 := by
    rw [multi_degree, Fintype.card_fin, hx]; omega
  have ey : (multi c).degree y = part c 0 := by
    rw [multi_degree, Fintype.card_fin, hy]; omega
  have step (v : Fin n) : F ((cut c x y).degree v) =
      F ((multi c).degree v) +
      (if v = x then F ((n:ℝ)/2+w-1) - F ((n:ℝ)/2+w) else 0) +
      (if v = y then F ((n:ℝ)/2-w-1) - F ((n:ℝ)/2-w) else 0) := by
    rw [cut_degree hxy]
    by_cases hvx : v = x
    · subst v
      simp only [true_or, ite_true, hnxy, ite_false, ex, Nat.cast_sub (by omega : 1 ≤ part c 1),
        Nat.cast_one, parts_real hw]
      ring
    by_cases hvy : v = y
    · subst v
      simp only [or_true, ite_true, hvx, ite_false, ey, Nat.cast_sub (by omega : 1 ≤ part c 0),
        Nat.cast_one, hw]
      ring
    simp [hvx,hvy]
  simp_rw [step]
  rw [sum_add_distrib, sum_add_distrib]
  simp

theorem mom_cut (hn : 4 ≤ n) (hc : part c 0 = n/2) (x y : Fin n)
    (hx : c x = 0) (hy : c y = 1) {w : ℝ} (hw : (part c 0 : ℝ) = (n:ℝ)/2-w) :
    momOne (cut c x y) = -(n:ℝ)*w^2 - 2*n + 2 ∧
    momTwo (cut c x y) = (n:ℝ)*w^2*((n:ℝ)^2-3*w^2) + 2*((n:ℝ)-1)^2 - 12*((n:ℝ)-1)*w^2 ∧
    (∀ v, (n:ℝ)/2-(w+1) ≤ (cut c x y).degree v ∧
      ((cut c x y).degree v:ℝ) ≤ (n:ℝ)/2+(w+1)) := by
  have hw0 : 0 ≤ w := by
    have e : (2:ℝ)*part c 0 ≤ n := by exact_mod_cast (show 2*part c 0 ≤ n by omega)
    linarith only [hw, e]
  obtain ⟨o, t, d⟩ := mom_multi hw0 hw
  refine ⟨?_, ?_, ?_⟩
  · unfold momOne momShift at o ⊢
    rw [cut_sum_vals hn hc x y hx hy hw (fun j => j^2 - (n:ℝ)^2/4), o]
    ring
  · unfold momTwo momShift at t ⊢
    rw [cut_sum_vals hn hc x y hx hy hw (fun j => (j^2 - (n:ℝ)^2/4)^2), t]
    ring
  · intro v
    have hxy : c x ≠ c y := by rw [hx, hy]; decide
    have hlo : (↑((multi c).degree v):ℝ)-1 ≤ (cut c x y).degree v := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show (multi c).degree v ≤ (cut c x y).degree v + 1 by
        rw [cut_degree hxy]; split <;> omega)
    have hhi : ((cut c x y).degree v:ℝ) ≤ (multi c).degree v := by
      exact_mod_cast (show (cut c x y).degree v ≤ (multi c).degree v by
        rw [cut_degree hxy]; split <;> omega)
    constructor <;> linarith only [(d v).1, (d v).2, hlo, hhi]

end Six
