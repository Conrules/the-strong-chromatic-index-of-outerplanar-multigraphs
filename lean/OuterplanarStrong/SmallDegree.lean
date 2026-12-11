import OuterplanarStrong.Contract
import OuterplanarStrong.CycleBridge

open Finset
open scoped BigOperators

namespace OuterplanarStrong.Multigraph

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

noncomputable def touching (e : E) : Finset E := by
  classical
  exact (G.star (G.src e) ∪ G.star (G.dst e)).erase e

theorem mem_touching {e f : E} :
    f ∈ G.touching e ↔ f ≠ e ∧ ∃ x, G.Incident x e ∧ G.Incident x f := by
  classical
  simp only [touching, mem_erase, mem_union, mem_star]
  constructor
  · rintro ⟨h,h' | h'⟩
    · exact ⟨h,G.src e,Or.inl rfl,h'⟩
    · exact ⟨h,G.dst e,Or.inr rfl,h'⟩
  · rintro ⟨h,x,hx,hf⟩
    rcases hx with hx | hx
    · exact ⟨h,Or.inl (hx.symm ▸ hf)⟩
    · exact ⟨h,Or.inr (hx.symm ▸ hf)⟩

theorem touching_symm {e f : E} (h : f ∈ G.touching e) : e ∈ G.touching f := by
  obtain ⟨hne,x,he,hf⟩ := G.mem_touching.mp h
  exact G.mem_touching.mpr ⟨Ne.symm hne,x,hf,he⟩

theorem touching_card_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (e : E) :
    (G.touching e).card ≤ 2 * (D - 1) := by
  classical
  have hu : e ∈ G.star (G.src e) := G.mem_star.mpr (Or.inl rfl)
  have hv : e ∈ G.star (G.dst e) := G.mem_star.mpr (Or.inr rfl)
  have heq : G.touching e =
      (G.star (G.src e)).erase e ∪ (G.star (G.dst e)).erase e := by
    ext f
    simp only [touching,mem_erase,mem_union]
    tauto
  rw [heq]
  refine (card_union_le _ _).trans ?_
  rw [card_erase_of_mem hu,card_erase_of_mem hv]
  have h₁ := hD (G.src e)
  have h₂ := hD (G.dst e)
  unfold degree at h₁ h₂
  omega

noncomputable def twoStep (e : E) : Finset E := by
  classical
  exact G.touching e ∪ (G.touching e).biUnion (fun f => (G.touching f).erase e)

theorem mem_twoStep_of_conflict {e f : E} (hne : e ≠ f) (hc : G.Conflict e f) :
    f ∈ G.twoStep e := by
  classical
  obtain ⟨u,v,hu,hv,heq | hadj⟩ := hc
  · subst v
    exact mem_union_left _ (G.mem_touching.mpr ⟨Ne.symm hne,u,hu,hv⟩)
  · obtain ⟨g,hgu,hgv,_⟩ := hadj
    by_cases hge : g = e
    · subst g
      exact mem_union_left _ (G.mem_touching.mpr ⟨Ne.symm hne,v,hgv,hv⟩)
    · by_cases hgf : g = f
      · subst g
        exact mem_union_left _ (G.mem_touching.mpr ⟨Ne.symm hne,u,hu,hgu⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨g,?_,?_⟩)
        · exact G.mem_touching.mpr ⟨hge,u,hu,hgu⟩
        · exact mem_erase.mpr ⟨Ne.symm hne,G.mem_touching.mpr ⟨Ne.symm hgf,v,hgv,hv⟩⟩

theorem twoStep_card_le {t : ℕ} (h : ∀ e, (G.touching e).card ≤ t) (e : E) :
    (G.twoStep e).card ≤ t + t * (t - 1) := by
  classical
  calc
    _ ≤ (G.touching e).card + ((G.touching e).biUnion (fun f => (G.touching f).erase e)).card :=
      card_union_le _ _
    _ ≤ (G.touching e).card + ∑ f ∈ G.touching e, ((G.touching f).erase e).card :=
      Nat.add_le_add_left (card_biUnion_le) _
    _ ≤ t + ∑ _f ∈ G.touching e, (t - 1) := by
      refine Nat.add_le_add (h e) (sum_le_sum fun f hf => ?_)
      rw [card_erase_of_mem (G.touching_symm hf)]
      exact Nat.sub_le_sub_right (h f) 1
    _ = t + (G.touching e).card * (t - 1) := by simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (h e)) _

theorem strongColoring_of_twoStep_bound {q : ℕ}
    (h : ∀ e, (G.twoStep e).card < q) : G.StrongColoring q := by
  classical
  let l := allEdges E
  have hNodup : l.Nodup := allEdges_nodup
  have hb : ∀ e ∈ l, (RelationColoring.neighbors G.Conflict e l).length < q := by
    intro e _
    let near := RelationColoring.neighbors G.Conflict e l
    have hnn : near.Nodup := by
      unfold near RelationColoring.neighbors
      exact List.Nodup.filter _ hNodup
    have hsub : near.toFinset ⊆ G.twoStep e := by
      intro f hf
      have hn := (RelationColoring.mem_neighbors G.Conflict e f l).mp (List.mem_toFinset.mp hf)
      exact G.mem_twoStep_of_conflict hn.2.1 hn.2.2
    rw [← List.toFinset_card_of_nodup hnn]
    exact (Finset.card_le_card hsub).trans_lt (h e)
  obtain ⟨c,hc,hproper⟩ := RelationColoring.colorable_of_neighbor_bound G.Conflict
    (fun _ _ h => G.conflict_symm h) l q hNodup hb
  refine ⟨fun e => ⟨c e,hc e (mem_allEdges e)⟩,?_⟩
  intro e f hne hconf heq
  exact hproper e (mem_allEdges e) f (mem_allEdges f) hne hconf (congrArg Fin.val heq)

theorem strongColoring_degree_two (hD : ∀ v, G.degree v ≤ 2) : G.StrongColoring 5 := by
  apply G.strongColoring_of_twoStep_bound
  intro e
  have hb := G.twoStep_card_le (t := 2) (fun f => G.touching_card_le hD f) e
  omega

theorem strongColoring_degree_one (hD : ∀ v, G.degree v ≤ 1) : G.StrongColoring 1 := by
  apply G.strongColoring_of_twoStep_bound
  intro e
  have hb := G.twoStep_card_le (t := 0) (fun f => G.touching_card_le hD f) e
  omega

theorem strongColoring_degree_zero (hD : ∀ v, G.degree v ≤ 0) : G.StrongColoring 0 := by
  classical
  have hempty (e : E) : False := by
    have hpos : 0 < G.degree (G.src e) := card_pos.mpr ⟨e,G.mem_star.mpr (Or.inl rfl)⟩
    exact (Nat.not_lt_zero _) (hpos.trans_le (hD (G.src e)))
  exact ⟨fun e => (hempty e).elim, fun e _ _ _ => (hempty e).elim⟩

theorem sum_degree [Fintype V] : (∑ x : V, G.degree x) = 2 * Fintype.card E := by
  classical
  have hdeg (x : V) : G.degree x = ∑ e : E, if G.Incident x e then (1 : ℕ) else 0 := by
    simp [degree,star]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e : E, (2 : ℕ) := by
      apply sum_congr rfl
      intro e _
      have hw (x : V) : (if G.Incident x e then (1 : ℕ) else 0) =
          (if x = G.src e then 1 else 0) + (if x = G.dst e then 1 else 0) := by
        by_cases hs : x = G.src e
        · subst x
          simp [Incident,G.loopless e]
        · by_cases hd : x = G.dst e
          · subst x
            simp [Incident,Ne.symm (G.loopless e)]
          · simp [Incident,hs,hd,eq_comm]
      simp_rw [hw,sum_add_distrib]
      simp
    _ = _ := by simp [Nat.mul_comm]

theorem card_le_vertices_mul_degree_div_two [Fintype V] {D : ℕ}
    (hD : ∀ x, G.degree x ≤ D) :
    Fintype.card E ≤ Fintype.card V * D / 2 := by
  have hs : (∑ x : V, G.degree x) ≤ Fintype.card V * D := by
    simpa using (Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => hD x))
  rw [G.sum_degree] at hs
  omega

end OuterplanarStrong.Multigraph

namespace OuterplanarStrong

theorem upper_zero : UniversalBound 0 0 := fun G _ h => G.strongColoring_degree_zero h
theorem upper_one : UniversalBound 1 1 := fun G _ h => G.strongColoring_degree_one h
theorem upper_two : UniversalBound 2 5 := fun G _ h => G.strongColoring_degree_two h

theorem old_bound_holds_on_five_vertices {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) {D : ℕ} (hV : Fintype.card V ≤ 5) (hD : ∀ x, G.degree x ≤ D) :
    G.StrongColoring (max (3*D-3) (5*D/2)) := by
  have h1 := G.card_le_vertices_mul_degree_div_two hD
  have h2 := Nat.div_le_div_right (Nat.mul_le_mul_right D hV) (c := 2)
  exact G.strongColoring_mono (h1.trans (h2.trans (le_max_right _ _))) G.strongColoring_card

end OuterplanarStrong
