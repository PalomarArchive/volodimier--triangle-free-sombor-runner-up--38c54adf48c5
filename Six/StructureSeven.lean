module
public import Six.ReduceNonbip

/-!
Small orders. On seven vertices the incidence bound, with centre
three, can be majorized by a quadratic in each vertex degree. Only
the zeroth, first and second degree moments are then needed.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]

private lemma seven_cap (hG : G.CliqueFree 3) (hnb : ¬ Bicol G)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ 7)
    (A B C t : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hdeg : ∀ d : ℕ, d ≤ 4 →
      N 6 (k-1) * ((d:ℝ)^2 + 9) - b 7 k 9 d ≤ A * (d:ℝ)^2 + B * d + C)
    (ht : A * 60 + B * 20 + 7 * C < 6 * (k:ℝ) * N 7 k * t) : f G k < t := by
  have he : edges G ≤ 10 := by
    have h := nonbip_deficit G (by decide) hG hnb
    rw [red_turan_product] at h
    norm_num [h0] at h
    linarith
  have hZ : Z G ≤ 60 := by
    have h := nonbip_Z G hG hnb
    norm_num at h
    linarith
  have hle : N 6 (k-1) * (Z G + 7 * 9) - ∑ v, b 7 k 9 (G.degree v) ≤
      A * 60 + B * 20 + 7 * C := by
    have h9 : (7:ℝ) * 9 = ∑ _v : Fin 7, (9:ℝ) := by simp
    rw [Z, h9, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ v, (A * (G.degree v:ℝ)^2 + B * G.degree v + C) := by
        refine sum_le_sum fun v _ => hdeg _ ?_
        have := nonbip_degree G hG hnb v
        omega
      _ = A * Z G + B * (2 * edges G) + 7 * C := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, edge_degree_sum,
          sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Z, Nat.cast_ofNat]
      _ ≤ _ := by
        have h₂ : 2 * edges G ≤ 20 := by linarith
        gcongr
  have hp := cap_le G hk (by norm_num : (0:ℝ) ≤ 9)
  rw [Fintype.card_fin, Nat.cast_ofNat, show 7 - 1 = 6 from rfl] at hp
  have hu := hp.trans_lt (hle.trans_lt ht)
  have hc := centred_identity G k (Real.sqrt k * 3)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hc
  have hn : 0 ≤ ∑ s ∈ sets G k, (weight G s - Real.sqrt k * 3)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hp₁ : 0 < k := by omega
  have hp₂ : 0 < N 7 k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  rw [f, div_lt_iff₀ hp₂, div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * (Real.sqrt k * 3) by positivity)
  rw [hc, show 2 * (Real.sqrt k * 3) * (t * N 7 k * Real.sqrt k) =
        6 * k * N 7 k * t by
      linear_combination 6 * t * N 7 k * Real.sq_sqrt (Nat.cast_nonneg k)]
  linarith only [hn, hu]

/-- At seven vertices the non-bipartite graphs also lose at the three
group sizes where the edge-deficit estimate alone is insufficient. -/
theorem nonbip_seven_small (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) :
    f G 2 < 1.8 ∧ f G 3 < 2.5 ∧ f G 4 < 2.825 := by
  refine ⟨?_, ?_, ?_⟩
  · apply seven_cap G hG hnb (by decide) (by decide) 4 9 0 _ (by norm_num) (by norm_num)
    · intro d hd
      interval_cases d <;> norm_num [N,b,Nat.choose]
    · norm_num [N,Nat.choose]
  · apply seven_cap G hG hnb (by decide) (by decide) 15 30 6 _ (by norm_num) (by norm_num)
    · intro d hd
      interval_cases d <;> norm_num [N,b,Nat.choose]
    · norm_num [N,Nat.choose]
  · apply seven_cap G hG hnb (by decide) (by decide) 11 80 10 _ (by norm_num) (by norm_num)
    · intro d hd
      interval_cases d <;> norm_num [N,b,Nat.choose]
    · norm_num [N,Nat.choose]

end Six
