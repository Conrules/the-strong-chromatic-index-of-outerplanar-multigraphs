import OuterplanarStrong.Basic
import OuterplanarStrong.SupportEmbedding
import Mathlib.Logic.Equiv.Fintype

open Finset

namespace OuterplanarStrong.Multigraph

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E)

set_option linter.unusedSectionVars false

/-- Vertices with at least two neighbors in the simple support. -/
def CoreVertex (x : V) : Prop :=
  ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b

def coreGraph : SimpleGraph {x : V // G.CoreVertex x} :=
  G.support.induce {x | G.CoreVertex x}

@[simp] theorem coreGraph_adj {x y : {x : V // G.CoreVertex x}} :
    G.coreGraph.Adj x y ↔ G.Adj x.val y.val :=
  Iff.rfl

def LeafAt (w r : V) : Prop :=
  G.Adj w r ∧ ∀ z, G.Adj w z → z = r

theorem noncore_unique {x y z : V} (h : ¬ G.CoreVertex x)
    (hy : G.Adj x y) (hz : G.Adj x z) : y = z := by
  by_contra hne
  exact h ⟨y, z, hne, hy, hz⟩

theorem leafAt_of_noncore {w r : V} (h : ¬ G.CoreVertex w) (adj : G.Adj w r) :
    G.LeafAt w r :=
  ⟨adj, fun _ hz => G.noncore_unique h hz adj⟩

theorem not_core_of_leafAt {w r : V} (h : G.LeafAt w r) : ¬ G.CoreVertex w := by
  rintro ⟨x, y, hne, hx, hy⟩
  exact hne ((h.2 x hx).trans (h.2 y hy).symm)

theorem adj_ne {x y : V} (h : G.Adj x y) : x ≠ y := by
  obtain ⟨_, _, _, hne⟩ := h
  exact hne

theorem incident_eq_either {e : E} {x y z : V}
    (hx : G.Incident x e) (hy : G.Incident y e) (hxy : x ≠ y)
    (hz : G.Incident z e) : z = x ∨ z = y := by
  unfold Incident at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first | exact (hxy (hx.symm.trans hy)).elim |
      exact Or.inl (hz.symm.trans hx) | exact Or.inr (hz.symm.trans hy)

theorem incident_other {e : E} {x : V} (hx : G.Incident x e) :
    ∃ y, G.Incident y e ∧ G.Adj x y := by
  rcases hx with h | h
  · exact ⟨G.dst e, Or.inr rfl, h ▸ G.adj_src_dst e⟩
  · exact ⟨G.src e, Or.inl rfl, h ▸ G.adj_symm (G.adj_src_dst e)⟩

theorem incident_root_of_leaf {w r : V} (hl : G.LeafAt w r)
    {e : E} (hw : G.Incident w e) : G.Incident r e := by
  obtain ⟨z, hz, adj⟩ := G.incident_other hw
  exact hl.2 z adj ▸ hz

theorem restrict_support_le (P : E → Prop) : (G.restrict P).support ≤ G.support := by
  rintro x y ⟨e, hx, hy, hxy⟩
  exact ⟨e, hx, hy, hxy⟩

theorem outerplanar_restrict {P : E → Prop} (out : Support.Outerplanar G.support) :
    Support.Outerplanar (G.restrict P).support :=
  Support.Outerplanar.mono (G.restrict_support_le P) out

theorem degree_restrict_le [Fintype E] (P : E → Prop) [Fintype {e : E // P e}] (x : V) :
    (G.restrict P).degree x ≤ G.degree x := by
  classical
  unfold degree
  have h : ((G.restrict P).star x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.star x := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact G.mem_star.mpr ((G.restrict P).mem_star.mp hf)
  simpa only [Finset.card_map] using Finset.card_le_card h

/-- Retain every conflict witness when the only discarded copies are leaf edges. -/
theorem conflict_restrict_of_deleted_leaf {P : E → Prop}
    (hP : ∀ e, ¬ P e → ∃ w r, G.LeafAt w r ∧ G.Incident w e)
    {e f : {e : E // P e}} (h : G.Conflict e f) : (G.restrict P).Conflict e f := by
  classical
  obtain ⟨x, y, hx, hy, hxy | hxy⟩ := h
  · exact ⟨x, y, hx, hy, Or.inl hxy⟩
  obtain ⟨g, gx, gy, gxy⟩ := hxy
  refine ⟨x, y, hx, hy, Or.inr ?_⟩
  by_cases hg : P g
  · exact ⟨⟨g, hg⟩, gx, gy, gxy⟩
  obtain ⟨w, r, hl, gw⟩ := hP g hg
  rcases G.incident_eq_either gx gy gxy gw with rfl | rfl
  · have eq := hl.2 y ⟨g, gx, gy, gxy⟩
    exact ⟨e, hx, eq.symm ▸ G.incident_root_of_leaf hl hx, gxy⟩
  · have eq := hl.2 x ⟨g, gy, gx, gxy.symm⟩
    exact ⟨f, eq.symm ▸ G.incident_root_of_leaf hl hy, hy, gxy⟩

/-- With a leaf edge, all conflicts can be seen from the root or a core
neighbor of the root. -/
theorem leaf_conflict_cover {w r : V} (hl : G.LeafAt w r)
    {e f : E} (hw : G.Incident w e) (h : G.Conflict e f) :
    G.Incident r f ∨ ∃ z, G.CoreVertex z ∧ G.Adj r z ∧ G.Incident z f := by
  have hr := G.incident_root_of_leaf hl hw
  have fromNeighbor {z : V} (adj : G.Adj r z) (inc : G.Incident z f) :
      G.Incident r f ∨ ∃ z, G.CoreVertex z ∧ G.Adj r z ∧ G.Incident z f := by
    by_cases hz : G.CoreVertex z
    · exact Or.inr ⟨z, hz, adj, inc⟩
    · exact Or.inl (G.incident_root_of_leaf (G.leafAt_of_noncore hz (G.adj_symm adj)) inc)
  obtain ⟨x, y, hx, hy, relation⟩ := h
  rcases G.incident_eq_either hw hr (G.adj_ne hl.1) hx with rfl | rfl
  · rcases relation with rfl | adj
    · exact Or.inl (G.incident_root_of_leaf hl hy)
    · exact Or.inl (hl.2 y adj ▸ hy)
  · rcases relation with rfl | adj
    · exact Or.inl hy
    · exact fromNeighbor adj hy

noncomputable def closedConflicts [Fintype E] (e : E) : Finset E := by
  classical
  exact Finset.univ.filter (G.Conflict e)

@[simp] theorem mem_closedConflicts [Fintype E] {e f : E} :
    f ∈ G.closedConflicts e ↔ G.Conflict e f := by
  classical
  simp [closedConflicts]

/-- Extend a coloring across one leaf-edge copy if its closed conflict
neighborhood fits in the palette. -/
theorem leaf_color_extend [Fintype E] {K : ℕ} {e : E} {w r : V}
    (hl : G.LeafAt w r) (hw : G.Incident w e)
    (hbudget : (G.closedConflicts e).card ≤ K)
    (hcol : (G.restrict (fun f => f ≠ e)).StrongColoring K) : G.StrongColoring K := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let T : Finset {f : E // f ≠ e} := Finset.univ.filter (fun f => G.Conflict e f)
  have hsub : T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (G.closedConflicts e).erase e := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hf
    exact Finset.mem_erase.mpr ⟨g.property, G.mem_closedConflicts.mpr (Finset.mem_filter.mp hg).2⟩
  have hself : e ∈ G.closedConflicts e := G.mem_closedConflicts.mpr (G.conflict_self e)
  have pos := Finset.card_pos.mpr ⟨e, hself⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem hself] at hcount
  have ht : (T.image c).card < (Finset.univ : Finset (Fin K)).card := by
    have h := Finset.card_image_le (s := T) (f := c)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  refine ⟨fun f => if hf : f ≠ e then c ⟨f, hf⟩ else k, ?_⟩
  have forbid {f : E} (hf : f ≠ e) (hef : G.Conflict e f) : c ⟨f, hf⟩ ≠ k :=
    fun heq => hk (heq ▸ Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, rfl⟩)
  intro f g hfg hconf
  by_cases hf : f = e <;> by_cases hg : g = e
  · exact (hfg (hf.trans hg.symm)).elim
  · subst f
    simpa only [dif_neg (show ¬ e ≠ e from fun h => h rfl), dif_pos hg] using (forbid hg hconf).symm
  · subst g
    simpa only [dif_pos hf, dif_neg (not_not_intro rfl)] using forbid hf (G.conflict_symm hconf)
  · simp only [dif_pos hf, dif_pos hg]
    refine hc ⟨f, hf⟩ ⟨g, hg⟩ (fun he => hfg (congrArg Subtype.val he)) ?_
    exact G.conflict_restrict_of_deleted_leaf (P := fun f => f ≠ e)
      (fun a ha => ⟨w, r, hl, (not_not.mp ha : a = e).symm ▸ hw⟩) hconf

theorem card_two_stars_le [Fintype E] [DecidableEq E] {x y : V} (adj : G.Adj x y)
    {D : ℕ} (hdeg : ∀ z, G.degree z ≤ D) : (G.star x ∪ G.star y).card ≤ 2 * D - 1 := by
  classical
  obtain ⟨e, hx, hy, _⟩ := adj
  have hpos : 0 < (G.star x ∩ G.star y).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨G.mem_star.mpr hx, G.mem_star.mpr hy⟩⟩
  have hsum := Finset.card_union_add_card_inter (G.star x) (G.star y)
  have dx : (G.star x).card ≤ D := hdeg x
  have dy : (G.star y).card ≤ D := hdeg y
  omega

theorem card_triangle_stars_le [Fintype E] [DecidableEq E] {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    {D : ℕ} (hdeg : ∀ t, G.degree t ≤ D) :
    (G.star x ∪ G.star y ∪ G.star z).card ≤ 3 * D - 3 := by
  classical
  obtain ⟨a, ax, ay, hxy⟩ := xy
  obtain ⟨b, bx, bz, hxz⟩ := xz
  obtain ⟨c, cy, cz, hyz⟩ := yz
  have bc : b ≠ c := by
    intro eq
    have h := G.incident_eq_either bx bz hxz (eq.symm ▸ cy)
    exact h.elim (fun yx => hxy yx.symm) hyz
  have h1 : 0 < (G.star x ∩ G.star y).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨G.mem_star.mpr ax, G.mem_star.mpr ay⟩⟩
  have h2 : 2 ≤ ((G.star x ∪ G.star y) ∩ G.star z).card := by
    rw [← Finset.card_pair bc]
    apply Finset.card_le_card
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (G.mem_star.mpr bx), G.mem_star.mpr bz⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (G.mem_star.mpr cy), G.mem_star.mpr cz⟩
  have hxy := Finset.card_union_add_card_inter (G.star x) (G.star y)
  have hxyz := Finset.card_union_add_card_inter (G.star x ∪ G.star y) (G.star z)
  have dx : (G.star x).card ≤ D := hdeg x
  have dy : (G.star y).card ≤ D := hdeg y
  have dz : (G.star z).card ≤ D := hdeg z
  omega

end OuterplanarStrong.Multigraph
