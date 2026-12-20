module
public import Six.StructureIso

/-!
For the two candidate graphs, two adjacent vertices meet every open
neighbourhood. Therefore every vertex belongs to a connected induced
set of any admissible size, which implies strict score monotonicity.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ}

def Centres (H : SimpleGraph (Fin n)) : Prop :=
  ∃ a b, H.Adj a b ∧ ∀ z, H.Adj a z ∨ H.Adj b z

theorem multi_centres {c : Fin n → Fin 2} (h₀ : 0 < part c 0) (h₁ : 0 < part c 1) :
    Centres (multi c) := by
  obtain ⟨a, ha⟩ := card_pos.mp h₀
  obtain ⟨b, hb⟩ := card_pos.mp h₁
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hab : c a ≠ c b := by rw [ha', hb']; decide
  refine ⟨a,b,hab,fun z => ?_⟩
  by_cases h : c a = c z
  · exact Or.inr fun e => hab (h.trans e.symm)
  · exact Or.inl h

theorem cut_centres (hn : 4 ≤ n) {c : Fin n → Fin 2} (hc : part c 0 = n/2)
    {x y : Fin n} (hx : c x = 0) (hy : c y = 1) :
    Centres (cut c x y) := by
  have h := parts_two c
  rw [Fintype.card_fin] at h
  obtain ⟨a, ha, hax⟩ := exists_mem_ne (show 1 < part c 0 by omega) x
  obtain ⟨b, hb, hby⟩ := exists_mem_ne (show 1 < part c 1 by omega) y
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hab : c a ≠ c b := by rw [ha', hb']; decide
  have hay : a ≠ y := by intro e; rw [e, hy] at ha'; contradiction
  have hbx : b ≠ x := by intro e; rw [e, hx] at hb'; contradiction
  have ca (z : Fin n) (hz : c a ≠ c z) : (cut c x y).Adj a z :=
    ⟨hz, by simp [edge_adj, hax, hay]⟩
  have cb (z : Fin n) (hz : c b ≠ c z) : (cut c x y).Adj b z :=
    ⟨hz, by simp [edge_adj, hbx, hby]⟩
  refine ⟨a, b, ca b hab, fun z => ?_⟩
  by_cases h : c a = c z
  · exact Or.inr (cb _ fun e => hab (h.trans e.symm))
  · exact Or.inl (ca _ h)

variable {G H J : SimpleGraph (Fin n)}

theorem Centres.covers (hc : Centres H) (hk : 2 ≤ k) (hkn : k ≤ n) (z : Fin n) :
    ∃ s ∈ sets H k, z ∈ s := by
  obtain ⟨a,b,hab,h⟩ := hc
  by_cases ht : k = 2
  · subst k
    rcases h z with hz | hz
    · exact ⟨{z,a}, (mem_sets_two _).mpr ⟨z,a,hz.symm,rfl⟩, mem_insert_self _ _⟩
    · exact ⟨{z,b}, (mem_sets_two _).mpr ⟨z,b,hz.symm,rfl⟩, mem_insert_self _ _⟩
  have hsz : #({z,a,b} : Finset (Fin n)) ≤ k := by
    have := card_insert_le z ({a,b} : Finset (Fin n))
    rw [card_pair hab.ne] at this
    omega
  obtain ⟨s, hs, _, he⟩ := exists_subsuperset_card_eq (subset_univ _) hsz
    (by simpa using hkn : k ≤ #(univ : Finset (Fin n)))
  refine ⟨s, (mem_sets_iff _).mpr ⟨he, ?_⟩, hs (by simp)⟩
  let A : (s : Set (Fin n)) := ⟨a, hs (by simp)⟩
  let B : (s : Set (Fin n)) := ⟨b, hs (by simp)⟩
  have hAB : (H.induce (s : Set (Fin n))).Adj A B := hab
  refine (connected_iff_exists_forall_reachable _).mpr ⟨A, fun v => ?_⟩
  rcases h v with hv | hv
  · exact Adj.reachable hv
  · exact hAB.reachable.trans (Adj.reachable hv)

private theorem missing_pair (hne : ¬ H ≤ G) :
    ∃ v w, H.Adj v w ∧ ¬ G.Adj v w := by
  simpa only [le_iff_adj, not_forall, exists_prop] using hne

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel J.Adj]

/-- A proper subgraph of a candidate loses at every group size. -/
theorem subgraph_strict (hc : Centres H) (hk : 2 ≤ k) (hkn : k ≤ n) (h : G < H) :
    f G k < f H k := by
  have hle (v : Fin n) : G.neighborFinset v ⊆ H.neighborFinset v := by
    intro w hw
    exact (H.mem_neighborFinset _ _).mpr (h.le ((G.mem_neighborFinset _ _).mp hw))
  have hd (v : Fin n) : (G.degree v : ℝ)^2 ≤ (H.degree v : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (card_le_card (hle v))) _
  have hs : sets G k ⊆ sets H k := by
    intro s hsg
    obtain ⟨he,hg⟩ := (mem_sets_iff _).mp hsg
    exact (mem_sets_iff _).mpr ⟨he, hg.mono (fun _ _ h' => h.le h')⟩
  obtain ⟨v, w, hvw, hne⟩ := missing_pair h.not_ge
  have hv : G.degree v < H.degree v := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (hle v)).mpr ⟨w, (H.mem_neighborFinset _ _).mpr hvw,
      fun hw => hne ((G.mem_neighborFinset _ _).mp hw)⟩
  have hv' : (G.degree v : ℝ)^2 < (H.degree v : ℝ)^2 :=
    pow_lt_pow_left₀ (by exact_mod_cast hv) (by positivity) (by decide)
  obtain ⟨s,hs',hvs⟩ := hc.covers hk hkn v
  have hsc : score G k < score H k := by
    unfold score
    calc
      _ ≤ ∑ t ∈ sets H k, weight G t :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Real.sqrt_nonneg _)
      _ < _ := by
        apply sum_lt_sum
        · intro t _
          exact Real.sqrt_le_sqrt (sum_le_sum (fun i _ => hd i))
        · refine ⟨s,hs', Real.sqrt_lt_sqrt (sum_nonneg fun _ _ => sq_nonneg _) ?_⟩
          exact sum_lt_sum (fun i _ => hd i) ⟨v,hvs,hv'⟩
  have hn : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have hk' : 0 < k := by omega
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_right hsc (by positivity)) hn

/-- A subgraph of any copy compares to the original candidate, with
equality precisely for copies. -/
theorem subgraph_compare (hc : Centres H) (hk : 2 ≤ k) (hkn : k ≤ n)
    (h : G ≤ H) (he : Nonempty (H ≃g J)) :
    f G k ≤ f J k ∧ (f G k = f J k ↔ Nonempty (G ≃g J)) := by
  have iso_score (e : Nonempty (G ≃g J)) : f G k = f J k := by rw [f, f, score_iso e.some]
  rcases h.eq_or_lt with heq | hlt
  · have e : Nonempty (G ≃g J) := heq.symm ▸ he
    exact ⟨(iso_score e).le, fun _ => e, iso_score⟩
  · have hJ : f H k = f J k := by rw [f, f, score_iso he.some]
    have lt := lt_of_lt_of_eq (subgraph_strict hc hk hkn hlt) hJ
    exact ⟨lt.le, fun eq => (lt.ne eq).elim, iso_score⟩

end Six
