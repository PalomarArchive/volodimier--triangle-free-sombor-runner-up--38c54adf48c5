module
public import Six.LossShape
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

variable {n k : ℕ} {c : Fin n → Fin 2} {x y : Fin n} {s : Finset (Fin n)}

/-- All k-sets inducing a disconnected graph. -/
def excluded (G : SimpleGraph (Fin n)) (k : ℕ) :=
  (univ : Finset (Fin n)).powersetCard k \ sets G k

/-- One side of a bipartition. -/
def sideOf (c : Fin n → Fin 2) (i : Fin 2) := univ.filter (fun v => c v = i)

/-- Both endpoints and k-2 further vertices on the side of x. -/
def detached (c : Fin n → Fin 2) (x y : Fin n) (k : ℕ) :=
  (((sideOf c (c x)).erase x).powersetCard (k-2)).image (fun t => insert x (insert y t))

theorem mem_sideOf {i : Fin 2} {v : Fin n} : v ∈ sideOf c i ↔ c v = i := by
  simp [sideOf]

theorem card_sideOf (c : Fin n → Fin 2) (i : Fin 2) : (sideOf c i).card = part c i := rfl

theorem mem_excluded {G : SimpleGraph (Fin n)} :
    s ∈ excluded G k ↔ s.card = k ∧ s ∉ sets G k := by
  simp only [excluded, mem_sdiff,mem_powersetCard,subset_univ,true_and]

private theorem no_neighbour (G : SimpleGraph (Fin n)) (hk : 2 ≤ k) (hx : x ∈ s)
    (h : ∀ z ∈ s, ¬ G.Adj x z) : s ∉ sets G k := by
  intro hs
  obtain ⟨hc, hconn⟩ := (mem_sets_iff G).mp hs
  have : Nontrivial (s : Set (Fin n)) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp (by omega : 1 < s.card)).coe
  obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨x,hx⟩
  exact h z z.property hz

private theorem double_star (G : SimpleGraph (Fin n)) (hs : s.card = k) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : G.Adj x y) (h : ∀ z ∈ s, G.Adj x z ∨ G.Adj y z) : s ∈ sets G k := by
  refine (mem_sets_iff G).mpr ⟨hs, ?_⟩
  let a : (s : Set (Fin n)) := ⟨x,hx⟩
  let b : (s : Set (Fin n)) := ⟨y,hy⟩
  have hab : (G.induce (s : Set (Fin n))).Adj a b := hxy
  refine (connected_iff_exists_forall_reachable _).mpr ⟨a, fun z => ?_⟩
  rcases h z z.property with h' | h'
  · exact Adj.reachable h'
  · exact hab.reachable.trans (Adj.reachable h')

private theorem not_mono {i : Fin 2} (hk : 2 ≤ k)
    (hs : s ∈ (sideOf c i).powersetCard k) : s ∉ sets (multi c) k := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < s.card)
  exact no_neighbour (multi c) hk hz fun _ hw h =>
    h ((mem_sideOf.mp (hsub hz)).trans (mem_sideOf.mp (hsub hw)).symm)

theorem excluded_multi (c : Fin n → Fin 2) (hk : 2 ≤ k) :
    excluded (multi c) k = (sideOf c 0).powersetCard k ∪ (sideOf c 1).powersetCard k := by
  ext s
  rw [mem_excluded, mem_union]
  constructor
  · rintro ⟨hs,hd⟩
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < s.card)
    have mono : s ⊆ sideOf c (c z) := by
      intro w hw
      apply mem_sideOf.mpr
      by_contra hne
      refine hd (double_star (multi c) hs hw hz hne ?_)
      intro p _
      by_cases he : c w = c p
      · exact Or.inr fun h => hne (he.trans h.symm)
      · exact Or.inl he
    have H := mem_powersetCard.mpr ⟨mono,hs⟩
    rcases (show c z = 0 ∨ c z = 1 by omega) with hz0 | hz1
    · exact Or.inl (hz0 ▸ H)
    · exact Or.inr (hz1 ▸ H)
  · rintro (h|h) <;> exact ⟨(mem_powersetCard.mp h).2,not_mono hk h⟩

theorem side_disjoint (c : Fin n → Fin 2) (hk : 2 ≤ k) :
    Disjoint ((sideOf c 0).powersetCard k) ((sideOf c 1).powersetCard k) := by
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < s.card)
  have he := (mem_sideOf.mp (ha hv)).symm.trans (mem_sideOf.mp ((mem_powersetCard.mp ht).1 hv))
  exact Fin.zero_ne_one he

theorem mem_detached (hxy : c x ≠ c y) (hk : 2 ≤ k) :
    s ∈ detached c x y k ↔ s.card = k ∧ x ∈ s ∧ y ∈ s ∧
      ∀ z ∈ s, z ≠ y → c z = c x := by
  have hne := ne_of_apply_ne c hxy
  rw [detached,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    have hy : y ∉ t := fun h => hxy (mem_sideOf.mp (mem_erase.mp (hsub h)).2).symm
    have hx : x ∉ insert y t :=
      fun h => notMem_erase x _ (hsub ((mem_insert.mp h).resolve_left hne))
    refine ⟨by rw [card_insert_of_notMem hx,card_insert_of_notMem hy,hcard]; omega,
      mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),?_⟩
    intro z hz hzy
    rcases mem_insert.mp hz with rfl | hz
    · rfl
    · exact mem_sideOf.mp (mem_erase.mp (hsub ((mem_insert.mp hz).resolve_left hzy))).2
  · rintro ⟨hcard,hx,hy,h⟩
    have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
    refine ⟨(s.erase x).erase y,mem_powersetCard.mpr ⟨?_,?_⟩,by rw [insert_erase hy',insert_erase hx]⟩
    · intro z hz
      obtain ⟨hzy,hz⟩ := mem_erase.mp hz
      obtain ⟨hzx,hz⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨hzx,mem_sideOf.mpr (h z hz hzy)⟩
    · rw [card_erase_of_mem hy',card_erase_of_mem hx,hcard]
      omega

theorem detached_disjoint (hxy : c x ≠ c y) (hk : 3 ≤ k) :
    Disjoint (detached c x y k) (detached c y x k) := by
  have hk2 : 2 ≤ k := by omega
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨hc,_,_,hp⟩ := (mem_detached hxy hk2).mp hs
  obtain ⟨_,_,_,hq⟩ := (mem_detached hxy.symm hk2).mp ht
  have sub : s ⊆ {x,y} := by
    intro z hz
    simp only [mem_insert,mem_singleton]
    by_contra! h
    exact hxy ((hp z hz h.2).symm.trans (hq z hz h.1))
  have := (card_le_card sub).trans card_le_two
  omega

theorem detached_equal_two (_hxy : c x ≠ c y) :
    detached c x y 2 = detached c y x 2 := by
  simp [detached,insert_comm x y]

private theorem detached_straddles (hxy : c x ≠ c y) (hk : 2 ≤ k)
    (hs : s ∈ detached c x y k) : s ∈ sets (multi c) k := by
  obtain ⟨hc,hx,hy,_⟩ := (mem_detached hxy hk).mp hs
  refine double_star (multi c) hc hx hy hxy fun z _ => ?_
  by_cases he : c x = c z
  · exact Or.inr fun h => hxy (he.trans h.symm)
  · exact Or.inl he

theorem old_new_disjoint (hxy : c x ≠ c y) (hk : 2 ≤ k) :
    Disjoint (excluded (multi c) k) (detached c x y k ∪ detached c y x k) := by
  refine disjoint_left.mpr fun _ hs ht => (mem_excluded.mp hs).2 ?_
  exact (mem_union.mp ht).elim (detached_straddles hxy hk) (detached_straddles hxy.symm hk)

private theorem detached_excluded (hxy : c x ≠ c y) (hk : 2 ≤ k)
    (hs : s ∈ detached c x y k) : s ∈ excluded (cut c x y) k := by
  obtain ⟨hc,hx,hy,h⟩ := (mem_detached hxy hk).mp hs
  refine mem_excluded.mpr ⟨hc,no_neighbour _ hk hx ?_⟩
  · intro z hz ha
    obtain ⟨hne,hbad⟩ := cut_adj_iff.mp ha
    exact hbad (Or.inl ⟨rfl,by by_contra hzy; exact hne (h z hz hzy).symm⟩)

theorem excluded_cut (hxy : c x ≠ c y) (hk : 2 ≤ k) :
    excluded (cut c x y) k = excluded (multi c) k ∪ (detached c x y k ∪ detached c y x k) := by
  ext s
  rw [mem_union,mem_union]
  constructor
  · intro hs
    obtain ⟨hc,hbad⟩ := mem_excluded.mp hs
    by_cases h : s ∈ sets (multi c) k
    · right
      have hboth : x ∈ s ∧ y ∈ s := by
        by_contra hno
        apply hbad
        refine (mem_sets_iff _).mpr ⟨hc, Connected.mono ?_ ((mem_sets_iff _).mp h).2⟩
        intro p q hpq
        have hp : p.val ∈ s := p.property
        have hq : q.val ∈ s := q.property
        refine cut_adj_iff.mpr ⟨hpq,?_⟩
        rintro (⟨he,hf⟩|⟨he,hf⟩)
        · exact hno ⟨he ▸ hp,hf ▸ hq⟩
        · exact hno ⟨hf ▸ hq,he ▸ hp⟩
      obtain ⟨hx,hy⟩ := hboth
      rw [mem_detached hxy hk,mem_detached hxy.symm hk]
      by_contra! hboth
      obtain ⟨a,ha,hay,hax⟩ := hboth.1 hc hx hy
      obtain ⟨b,hb,hbx,hby⟩ := hboth.2 hc hy hx
      have hax' : a ≠ x := ne_of_apply_ne c hax
      have hby' : b ≠ y := ne_of_apply_ne c hby
      have hab : c a ≠ c b := by omega
      refine hbad (double_star (cut c x y) hc ha hb (cut_adj_iff.mpr ⟨hab,by simp [hax',hay]⟩) ?_)
      intro z _
      by_cases he : c a = c z
      · exact Or.inr (cut_adj_iff.mpr ⟨fun h => hab (he.trans h.symm),by simp [hbx,hby']⟩)
      · exact Or.inl (cut_adj_iff.mpr ⟨he,by simp [hax',hay]⟩)
    · exact Or.inl (mem_excluded.mpr ⟨hc,h⟩)
  · rintro (hs|hs|hs)
    · obtain ⟨hc,hno⟩ := mem_excluded.mp hs
      refine mem_excluded.mpr ⟨hc,fun h => hno ?_⟩
      exact (mem_sets_iff _).mpr
        ⟨hc,Connected.mono (G := (cut c x y).induce (s : Set (Fin n))) (fun _ _ ha => ha.1) ((mem_sets_iff _).mp h).2⟩
    · exact detached_excluded hxy hk hs
    · rw [cut_swap]
      exact detached_excluded hxy.symm hk hs

end Six
