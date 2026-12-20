module
public import Six.All

/-!
# Exact second place among all triangle-free graphs

All scores in the public statements are raw sums over connected induced
k-sets. Internal comparisons divide by the positive constant √k times
the number of k-sets. No restriction is placed on connectivity of the
whole graph.
-/

@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

/-- An eligible nonwinner attaining the largest remaining score.
Every graph tied with it is a relabelling of it. -/
def IsSecond {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) : Prop :=
  H.CliqueFree 3 ∧ ¬ Nonempty (H ≃g turanGraph n 2) ∧
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
    ¬ Nonempty (G ≃g turanGraph n 2) →
    score G k ≤ score H k ∧ (score G k = score H k ↔ Nonempty (G ≃g H))

variable {n k : ℕ}

private lemma raw_lt {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hk : 2 ≤ k) (hkn : k ≤ n) :
    f G k < f H k ↔ score G k < score H k := by
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (show 0 < k by omega) : (0:ℝ) < k)
  rw [f,f,div_lt_div_iff_of_pos_right (bin_pos hkn),div_lt_div_iff_of_pos_right hp]

private lemma raw_le {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hk : 2 ≤ k) (hkn : k ≤ n)
    (h : f G k ≤ f H k ∧ (f G k = f H k ↔ Nonempty (G ≃g H))) :
    score G k ≤ score H k ∧ (score G k = score H k ↔ Nonempty (G ≃g H)) := by
  have he : f G k = f H k ↔ score G k = score H k := by
    simp only [le_antisymm_iff, ← not_lt, raw_lt hk hkn]
  exact ⟨le_of_not_gt (fun hl => not_lt_of_ge h.1 ((raw_lt hk hkn).mpr hl)), he.symm.trans h.2⟩

/-- The excluded graph is the unique winner up to isomorphism. -/
theorem first_place (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hg : G.CliqueFree 3) :
    (turanGraph n 2).CliqueFree 3 ∧ score G k ≤ score (turanGraph n 2) k ∧
      (score G k = score (turanGraph n 2) k ↔ Nonempty (G ≃g turanGraph n 2)) := by
  have h : 3 ≤ Fintype.card (Fin n) := by simp; omega
  have hb := unique_of_lower G (r:=2) (by decide) hg (gap_constant_pos _ _ h hk
    (by simpa using hkn)) (labelled_gap h (by decide) (by omega) hk)
  rw [Fintype.card_fin] at hb
  exact ⟨turanGraph_cliqueFree (by decide : 0 < 2), hb⟩

/-- Both constructions exist at every order in the statement. -/
theorem witnesses (hn : 4 ≤ n) :
    ∃ (c d : Fin n → Fin 2) (x y : Fin n), part c 0 = n/2 ∧ part d 0 = n/2-1 ∧
      c x = 0 ∧ c y = 1 ∧ Nonempty (multi c ≃g turanGraph n 2) ∧
      (multi d).CliqueFree 3 ∧ ¬ Nonempty (multi d ≃g turanGraph n 2) ∧
      (cut c x y).CliqueFree 3 ∧ ¬ Nonempty (cut c x y ≃g turanGraph n 2) := by
  obtain ⟨c,d,x,y,hc,hd,hx,hy⟩ := exists_parts hn
  exact ⟨c,d,x,y,hc,hd,hx,hy,balanced_iso hc,candidates hn hc hd x y hx hy⟩

/-- Make the two parts less balanced by moving one vertex. -/
theorem move_runner_up (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hex : n ≠ 5 ∨ k ≠ 4)
    (hw : n % 2 = 0 ∨ k ≤ (if n < 11 then 4 else if n < 21 then 5 else if n < 53 then 6 else 7))
    (d : Fin n → Fin 2) (hd : part d 0 = n/2-1) :
    IsSecond (multi d) k := by
  obtain ⟨c,_,x,y,hc,_,hx,hy⟩ := exists_parts hn
  obtain ⟨hf,he,_⟩ := candidates hn hc hd x y hx hy
  refine ⟨hf,he,?_⟩
  intro G _ hg hne
  have h := general_case hn hk hkn hc hd x y hx hy (criteria hn hk hkn hc hd x y hx hy)
    hex G hg hne
  rw [ite_eq_left (show moveWins n k from hw)] at h
  exact raw_le hk hkn h

/-- Erase any one edge of the balanced complete bipartite graph. -/
theorem deletion_runner_up (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (ho : n % 2 = 1)
    (hw : (if n < 11 then 5 else if n < 21 then 6 else if n < 53 then 7 else 8) ≤ k)
    (c : Fin n → Fin 2) (hc : part c 0 = n/2) (x y : Fin n) (hx : c x = 0) (hy : c y = 1) :
    IsSecond (cut c x y) k := by
  obtain ⟨_,d,_,_,_,hd,_,_⟩ := exists_parts hn
  obtain ⟨_,_,hf,he⟩ := candidates hn hc hd x y hx hy
  refine ⟨hf,he,?_⟩
  intro G _ hg hne
  have h := general_case hn hk hkn hc hd x y hx hy (criteria hn hk hkn hc hd x y hx hy)
    (by split_ifs at hw <;> omega) G hg hne
  rw [ite_eq_right (show ¬ moveWins n k by unfold moveWins; split_ifs at * <;> omega)] at h
  exact raw_le hk hkn h

/-- The only exceptional shape is the cycle on five vertices. -/
theorem pentagon : IsSecond (cycleGraph 5) 4 := by
  obtain ⟨c,d,x,y,hc,hd,hx,hy⟩ := exists_parts (n:=5) (by decide)
  refine ⟨cycle5_free,cycle5_not_turan,?_⟩
  intro G _ hg hne
  exact raw_le (by decide) (by decide) (cycle_case hc hd x y hx hy
    (criteria (by decide) (by decide) (by decide) hc hd x y hx hy) G hg hne)

/-- For odd orders from 53 on, the two candidates exchange rank
strictly between group sizes seven and eight. -/
theorem cutoff_eight (hn : 53 ≤ n) (ho : n%2 = 1) (hk : 2 ≤ k) (hkn : k ≤ n)
    (c d : Fin n → Fin 2) (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) :
    (score (cut c x y) k < score (multi d) k ↔ k ≤ 7) ∧
    (score (multi d) k < score (cut c x y) k ↔ 8 ≤ k) := by
  have h := criteria (by omega) hk hkn hc hd x y hx hy
  have hw : moveWins n k ↔ k ≤ 7 := by
    unfold moveWins
    split_ifs <;> omega
  rcases le_or_gt k 7 with hl|hl
  · have ht := (raw_lt hk hkn).mp (h.move (by omega) (hw.mpr hl))
    exact ⟨iff_of_true ht hl, iff_of_false (not_lt_of_ge ht.le) (by omega)⟩
  · have ht := (raw_lt hk hkn).mp (h.erase (fun h => by have := hw.mp h; omega))
    exact ⟨iff_of_false (not_lt_of_ge ht.le) (by omega), iff_of_true ht hl⟩

/-- The preceding odd order still favours deletion for groups of seven. -/
theorem boundary_51 (c d : Fin 51 → Fin 2) (hc : part c 0 = 25) (hd : part d 0 = 24)
    (x y : Fin 51) (hx : c x = 0) (hy : c y = 1) :
    score (multi d) 7 < score (cut c x y) 7 := by
  have h := criteria (n:=51) (k:=7) (by decide) (by decide) (by decide) hc hd x y hx hy
  exact (raw_lt (by decide) (by decide)).mp (h.erase (by decide))

end Six
