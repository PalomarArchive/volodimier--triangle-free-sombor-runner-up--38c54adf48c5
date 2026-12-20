module
public import Six.ReduceNonbip
public import Connected.Whole

/-!
The degree gap and the connectivity correction separate complete bipartite
graphs of the two closest sizes from all other competitors, once the
explicit score estimates are in hand. This module gives the separation
bounds independently of the size of the graph.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS
variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private lemma orient_parts (hb : Bicol G) :
    ∃ c : Fin n → Fin 2, G ≤ multi c ∧ part c 0 ≤ part c 1 := by
  obtain ⟨d,hd⟩ := hb
  by_cases h : part d 0 ≤ part d 1
  · exact ⟨d,hd,h⟩
  let c := fun v => Equiv.swap (0 : Fin 2) 1 (d v)
  have he : multi c = multi d := by
    ext v w
    exact not_congr (Equiv.swap (0 : Fin 2) 1).apply_eq_iff_eq
  have hc : part c 0 = part d 1 := by
    unfold part c
    congr 1
    exact filter_congr (fun v _ => (show ∀ i : Fin 2, Equiv.swap 0 1 i = 0 ↔ i = 1 by decide) (d v))
  refine ⟨c, he.symm ▸ hd, ?_⟩
  have := parts_two d
  have := parts_two c
  omega

private lemma uneven_deficit (c : Fin n → Fin 2) (hle : G ≤ multi c) (hs : part c 0 + 2 ≤ n/2) :
    h1 n ≤ edges (turanGraph n 2) - edges G := by
  have hed : edges G ≤ edges (multi c) := by
    unfold edges
    exact_mod_cast card_le_card (edgeFinset_mono hle)
  refine le_trans ?_ (sub_le_sub_left hed _)
  rw [red_turan_product, edges_multi_two]
  have hsize := parts_two c
  rw [Fintype.card_fin] at hsize
  have hs' : (part c 0 : ℝ) + 2 ≤ ((n/2:ℕ):ℝ) := by exact_mod_cast hs
  have ht : (part c 1 : ℝ) = 2*((n/2:ℕ):ℝ) + (n%2:ℕ) - part c 0 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show part c 1 + part c 0 = 2 * (n/2) + n%2 by omega)
  rw [ht, h1]
  split_ifs with h
  · rw [h, Nat.cast_zero]
    nlinarith only [sq_nonneg (((n/2:ℕ):ℝ)-part c 0-2),hs']
  · rw [show n%2 = 1 by omega, Nat.cast_one]
    nlinarith only [sq_nonneg (((n/2:ℕ):ℝ)-part c 0-2),hs']

private lemma basic_loss (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hG : G.CliqueFree 3)
    {t : ℝ} (ht : t ≤ edges (turanGraph n 2) - edges G) :
    (n:ℝ)*t / (2*((n:ℝ)-1)) ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k) := by
  have h3 : 3 ≤ n := by omega
  have h := (mul_le_mul_of_nonneg_left ht (gap_constant_pos n k h3 hk hkn).le).trans
    (labelled_gap h3 (by decide : 2 ≤ 2) (by omega) hk G hG)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hkn' : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp := sub_pos.mpr hn'
  calc
    _ = (n:ℝ)*((Real.sqrt k * N n k / (2 * ((n:ℝ)-1)) * t) / Real.sqrt k / N n k) := by
        field_simp
    _ ≤ (n:ℝ)*((score (turanGraph n 2) k - score G k) / Real.sqrt k / N n k) := by gcongr
    _ = _ := by rw [sub_div, sub_div]; rfl

theorem red_moment_loss (hn : 4 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) (hG : G.CliqueFree 3)
    {t : ℝ} (ht : (n:ℝ)*t ≤ Z (turanGraph n 2) - Z G) :
    t - 1/4 ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k) := by
  let T := turanGraph n 2
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hkn' : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN : 0 ≤ N (n-1) (k-1) := by unfold N; positivity
  have hm := m_le T k
  rw [Fintype.card_fin] at hm
  have hc := centred_le G T k ((n:ℝ)/2) (by linarith) edge_z_two
  have hφ := (mul_le_mul_of_nonneg_left ht hN).trans
    (phi_gap G (by decide : 0 < 2) hk hG (((n:ℝ)/2)^2) (by linarith))
  rw [← mul_assoc, choose_mul (by omega : 3 ≤ n) hk] at hφ
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) * N n k by positivity)
  have he : (k:ℝ) * N n k * ((n:ℝ)*(f T k - f G k)) =
      2 * (Real.sqrt k * ((n:ℝ)/2)) * (score T k - score G k) := by
    unfold f
    field_simp
    rw [Real.sq_sqrt hk'.le]
  rw [he]
  refine le_trans ?_ hc
  change _ ≤ Q T k + _ * _ * m T k - _ at hφ
  linarith only [hφ, mul_le_mul_of_nonneg_left hm hk'.le]

theorem red_turan_moment (n : ℕ) :
    Z (turanGraph n 2) = (n:ℝ)*edges (turanGraph n 2) := by
  let c := colors n 2 (by decide)
  have he : edges (turanGraph n 2) = edges (multi c) := by
    congr 1
    exact (turan_colors _ _ _).symm
  have hz : Z (turanGraph n 2) = Z (multi c) := by
    congr 1
    exact (turan_colors _ _ _).symm
  rw [hz, he, whole_moment, edges_multi_two, Fintype.card_fin]

theorem nonbip_loss (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) :
    b0 n k ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k) := by
  have ht := nonbip_deficit G hn hG hnb
  rw [b0]
  split_ifs with h
  · exact basic_loss G hn hk hkn hG ht
  apply red_moment_loss G hn (by omega) hkn hG
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [mul_add, mul_div_cancel₀ _ (by linarith : (n:ℝ) ≠ 0), red_turan_moment]
  linarith only [nonbip_Z G hG hnb, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hn'.le)]

/-- Only the two closest splits survive unless one of the explicit bounds applies. -/
theorem reduction (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hG : G.CliqueFree 3) :
    (∃ c : Fin n → Fin 2, G ≤ multi c ∧ (part c 0 = n/2 ∨ part c 0 = n/2-1)) ∨
    (¬ Bicol G ∧ b0 n k ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k)) ∨
    b1 n k ≤ (n:ℝ)*(f (turanGraph n 2) k - f G k) := by
  by_cases hb : Bicol G
  · obtain ⟨c,hle,hs⟩ := orient_parts G hb
    by_cases h : part c 0 + 2 ≤ n/2
    · right; right
      have ht := uneven_deficit G c hle h
      rw [b1]
      split_ifs with h2
      · exact basic_loss G hn hk hkn hG ht
      exact red_moment_loss G hn (by omega) hkn hG
        ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)).trans
          (Z_gap G (by decide : 0 < 2) hG (n:ℝ) (.inl le_rfl)))
    have := parts_two c
    rw [Fintype.card_fin] at this
    exact .inl ⟨c,hle,by omega⟩
  · exact .inr (.inl ⟨hb, nonbip_loss G hn hk hkn hG hb⟩)
end Six
