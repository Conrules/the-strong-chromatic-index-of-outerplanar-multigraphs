import OuterplanarStrong.CoreSeparator
import OuterplanarStrong.CycleBridge
import OuterplanarStrong.ReductionPieces

namespace OuterplanarStrong.Multigraph

universe u v

open Support

variable {V : Type u} {E : Type v} (G : Multigraph V E)

set_option linter.unusedSectionVars false

section LiftSeparator

variable (S : Support.SeparatorOn G.coreGraph)

private def liftBoundary : Set V := Subtype.val '' S.boundary

private theorem mem_liftBoundary (x : {v : V // G.CoreVertex v}) :
    x.val ∈ liftBoundary G S ↔ x ∈ S.boundary := by
  constructor
  · rintro ⟨y,hy,hEq⟩
    exact (Subtype.ext hEq : y = x) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

private noncomputable def liftSide (x : V) : Bool := by
  classical
  exact if h : G.CoreVertex x then S.side ⟨x,h⟩
    else if h : ∃ y : {v : V // G.CoreVertex v}, G.Adj x y.val then
      S.side (Classical.choose h)
    else false

private theorem liftSide_core (x : {v : V // G.CoreVertex v}) :
    liftSide G S x.val = S.side x := by
  classical
  unfold liftSide
  rw [dif_pos x.property]

private theorem liftSide_adjacent_core {x : V} (hx : ¬ G.CoreVertex x)
    (y : {v : V // G.CoreVertex v}) (hxy : G.Adj x y.val) :
    liftSide G S x = S.side y := by
  classical
  have h : ∃ z : {v : V // G.CoreVertex v}, G.Adj x z.val := ⟨y,hxy⟩
  have hEq : Classical.choose h = y :=
    Subtype.ext (G.noncore_unique hx (Classical.choose_spec h) hxy)
  unfold liftSide
  rw [dif_neg hx, dif_pos h, hEq]

private theorem liftSide_adjacent_noncore {x y : V} (hx : ¬ G.CoreVertex x)
    (hy : ¬ G.CoreVertex y) (hxy : G.Adj x y) :
    liftSide G S x = false := by
  classical
  have h : ¬ ∃ z : {v : V // G.CoreVertex v}, G.Adj x z.val := by
    rintro ⟨z,hxz⟩
    exact hy (G.noncore_unique hx hxz hxy ▸ z.property)
  unfold liftSide
  rw [dif_neg hx, dif_neg h]

/-- A clique separator of the core extends across its pendant copies. -/
noncomputable def liftCoreSeparator : Support.SeparatorOn G.support where
  boundary := liftBoundary G S
  side := liftSide G S
  separate := by
    intro x y hxy hxB hyB
    by_cases hx : G.CoreVertex x <;> by_cases hy : G.CoreVertex y
    · let x' : {v // G.CoreVertex v} := ⟨x,hx⟩
      let y' : {v // G.CoreVertex v} := ⟨y,hy⟩
      change liftSide G S x'.val = liftSide G S y'.val
      rw [liftSide_core G S x',liftSide_core G S y']
      exact S.separate (x := x') (y := y') hxy
        (fun h => hxB ((mem_liftBoundary G S x').mpr h))
        (fun h => hyB ((mem_liftBoundary G S y').mpr h))
    · let x' : {v // G.CoreVertex v} := ⟨x,hx⟩
      exact (liftSide_core G S x').trans (liftSide_adjacent_core G S hy x' (G.adj_symm hxy)).symm
    · let y' : {v // G.CoreVertex v} := ⟨y,hy⟩
      exact (liftSide_adjacent_core G S hx y' hxy).trans (liftSide_core G S y').symm
    · rw [liftSide_adjacent_noncore G S hx hy hxy,
        liftSide_adjacent_noncore G S hy hx (G.adj_symm hxy)]
  clique := by
    intro x y hx hy
    obtain ⟨x',hx',rfl⟩ := hx
    obtain ⟨y',hy',rfl⟩ := hy
    exact (S.clique hx' hy').imp (congrArg Subtype.val) (G.coreGraph_adj.mp)
  internal := by
    intro b
    obtain ⟨x,y,hxy,hx,hy,hxb,hyb⟩ := S.internal b
    exact ⟨x.val,y.val,G.coreGraph_adj.mp hxy,
      fun h => hx ((mem_liftBoundary G S x).mp h),
      fun h => hy ((mem_liftBoundary G S y).mp h),
      (liftSide_core G S x).trans hxb,(liftSide_core G S y).trans hyb⟩

include S in
theorem lift_core_separator : Nonempty (Support.SeparatorOn G.support) :=
  ⟨G.liftCoreSeparator S⟩

end LiftSeparator

/-- Turn the circular chart of the core into the cycle and leaves chart
used by the coloring theorem. -/
def cycleLeafChart_of_core_rim {n : ℕ} (hn : 3 ≤ n)
    (p : {v : V // G.CoreVertex v} ≃ Fin n)
    (hRim : ∀ x y, G.coreGraph.Adj x y ↔ Support.Rim (p x) (p y))
    (hEdge : ∀ e, G.CoreVertex (G.src e) ∨ G.CoreVertex (G.dst e)) :
    G.CycleLeafChart n where
  core := p.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  length_ge := hn
  adj_core := by
    intro i j
    change G.coreGraph.Adj (p.symm i) (p.symm j) ↔ _
    rw [hRim]
    simp only [Equiv.apply_symm_apply, Support.Rim, Support.ringNext_eq_cycleNext]
  edge_meets_core := by
    intro e
    rcases hEdge e with hs | hd
    · refine ⟨p ⟨G.src e,hs⟩, Or.inl ?_⟩
      change G.src e = (p.symm (p ⟨G.src e,hs⟩)).val
      rw [Equiv.symm_apply_apply]
    · refine ⟨p ⟨G.dst e,hd⟩, Or.inr ?_⟩
      change G.dst e = (p.symm (p ⟨G.dst e,hd⟩)).val
      rw [Equiv.symm_apply_apply]
  leaf_unique := by
    intro x hx y z hxy hxz
    have hNo : ¬ G.CoreVertex x := by
      intro h
      have hne := hx (p ⟨x,h⟩)
      change x ≠ (p.symm (p ⟨x,h⟩)).val at hne
      exact hne (by rw [Equiv.symm_apply_apply])
    exact G.noncore_unique hNo hxy hxz

end OuterplanarStrong.Multigraph
