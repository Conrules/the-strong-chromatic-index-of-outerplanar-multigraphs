import OuterplanarStrong.ReductionPieces
import OuterplanarStrong.SupportDecomposition

open Finset

namespace OuterplanarStrong.Multigraph

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E) [Fintype E]

set_option linter.unusedSectionVars false

/-- A leaf-edge copy whose removal admits greedy color extension. -/
def Peelable (K : ℕ) : Prop :=
  ∃ e : E, ∃ w r : V, G.LeafAt w r ∧ G.Incident w e ∧ (G.closedConflicts e).card ≤ K

private theorem leaf_budget_of_small_core {D : ℕ} (hD : 3 ≤ D) (hdeg : ∀ x, G.degree x ≤ D)
    {w r : V} (hl : G.LeafAt w r) {e : E} (he : G.Incident w e)
    (unique : ∀ x y, G.CoreVertex x → G.CoreVertex y → G.Adj r x → G.Adj r y → x = y) :
    (G.closedConflicts e).card ≤ 3 * D - 2 := by
  classical
  by_cases has : ∃ x, G.CoreVertex x ∧ G.Adj r x
  · obtain ⟨x, cx, rx⟩ := has
    have hsub : G.closedConflicts e ⊆ G.star r ∪ G.star x := by
      intro f hf
      rcases G.leaf_conflict_cover hl he (G.mem_closedConflicts.mp hf) with hr | ⟨z, cz, rz, h⟩
      · exact mem_union_left _ (G.mem_star.mpr hr)
      · exact mem_union_right _ (G.mem_star.mpr (unique z x cz cx rz rx ▸ h))
    exact (card_le_card hsub).trans ((G.card_two_stars_le rx hdeg).trans (by omega))
  · have hsub : G.closedConflicts e ⊆ G.star r := by
      intro f hf
      rcases G.leaf_conflict_cover hl he (G.mem_closedConflicts.mp hf) with hr | ⟨z, cz, rz, _⟩
      · exact G.mem_star.mpr hr
      · exact (has ⟨z, cz, rz⟩).elim
    exact (card_le_card hsub).trans ((hdeg r).trans (by omega))

def EveryEdgeMeetsCore : Prop :=
  ∀ e : E, G.CoreVertex (G.src e) ∨ G.CoreVertex (G.dst e)

def CoreMinimumTwo : Prop :=
  ∀ r : {x : V // G.CoreVertex x}, ∃ x y : {x : V // G.CoreVertex x},
    x ≠ y ∧ G.coreGraph.Adj r x ∧ G.coreGraph.Adj r y

/-- Either a leaf copy can be deleted, or every edge meets a non-leaf
vertex and the induced core has minimum support degree two. -/
theorem peel_or_core {D : ℕ} (hD : 3 ≤ D) (hdeg : ∀ x, G.degree x ≤ D) :
    G.Peelable (3 * D - 2) ∨ (G.EveryEdgeMeetsCore ∧ G.CoreMinimumTwo) := by
  classical
  by_cases covers : G.EveryEdgeMeetsCore
  · by_cases low : G.CoreMinimumTwo
    · exact Or.inr ⟨covers, low⟩
    · left
      unfold CoreMinimumTwo at low
      push Not at low
      obtain ⟨r, hr⟩ := low
      have noncore : ∃ w, ¬ G.CoreVertex w ∧ G.Adj r.val w := by
        by_contra no
        obtain ⟨x, y, ne, hx, hy⟩ := r.property
        have hx' : G.CoreVertex x := by
          by_contra not
          exact no ⟨x, not, hx⟩
        have hy' : G.CoreVertex y := by
          by_contra not
          exact no ⟨y, not, hy⟩
        exact hr ⟨x, hx'⟩ ⟨y, hy'⟩ (fun eq => ne (congrArg Subtype.val eq)) hx hy
      obtain ⟨w, hw, adj⟩ := noncore
      have hl := G.leafAt_of_noncore hw (G.adj_symm adj)
      obtain ⟨e, _, inc, _⟩ := adj
      refine ⟨e, w, r.val, hl, inc, G.leaf_budget_of_small_core hD hdeg hl inc ?_⟩
      intro x y cx cy rx ry
      by_contra ne
      exact hr ⟨x, cx⟩ ⟨y, cy⟩ (fun eq => ne (congrArg Subtype.val eq)) rx ry
  · left
    unfold EveryEdgeMeetsCore at covers
    push Not at covers
    obtain ⟨e, hs, ht⟩ := covers
    have hl := G.leafAt_of_noncore hs (G.adj_src_dst e)
    refine ⟨e, G.src e, G.dst e, hl, Or.inl rfl, G.leaf_budget_of_small_core hD hdeg hl (Or.inl rfl) ?_⟩
    exact fun _ _ _ _ hx hy => G.noncore_unique ht hx hy

/-- A triangular ear of the core either permits deletion of an attached leaf
copy or is already a triangular ear of the entire support. -/
theorem peel_or_triangleEar {D : ℕ} (hdeg : ∀ x, G.degree x ≤ D)
    (A : Support.TriangleEar G.coreGraph) :
    G.Peelable (3 * D - 2) ∨ Nonempty (Support.TriangleEar G.support) := by
  classical
  by_cases allCore : ∀ u, G.Adj A.v.val u → G.CoreVertex u
  · right
    refine ⟨⟨A.v.val, A.x.val, A.y.val, A.vx, A.vy, A.xy, ?_⟩⟩
    intro u adj
    rcases A.neighbors (w := ⟨u, allCore u adj⟩) adj with hx | hy
    · exact Or.inl (congrArg Subtype.val hx)
    · exact Or.inr (congrArg Subtype.val hy)
  · left
    push Not at allCore
    obtain ⟨w, adj, hw⟩ := allCore
    have hl := G.leafAt_of_noncore hw (G.adj_symm adj)
    obtain ⟨e, _, inc, _⟩ := adj
    refine ⟨e, w, A.v.val, hl, inc, ?_⟩
    have hsub : G.closedConflicts e ⊆ G.star A.v.val ∪ G.star A.x.val ∪ G.star A.y.val := by
      intro f hf
      rcases G.leaf_conflict_cover hl inc (G.mem_closedConflicts.mp hf) with h | ⟨z, hz, vz, h⟩
      · exact mem_union_left _ (mem_union_left _ (G.mem_star.mpr h))
      · rcases A.neighbors (w := ⟨z, hz⟩) vz with hx | hy
        · exact mem_union_left _ (mem_union_right _ (G.mem_star.mpr (congrArg Subtype.val hx ▸ h)))
        · exact mem_union_right _ (G.mem_star.mpr (congrArg Subtype.val hy ▸ h))
    have htri := G.card_triangle_stars_le A.vx A.vy A.xy hdeg
    exact (card_le_card hsub).trans (htri.trans (by omega))

end OuterplanarStrong.Multigraph
