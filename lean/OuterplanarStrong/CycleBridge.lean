import OuterplanarStrong.Basic
import OuterplanarStrong.CycleUpper
import OuterplanarStrong.SupportEmbedding

namespace OuterplanarStrong

namespace Support

/-- The two circular index conventions give the same successor. -/
theorem ringNext_eq_cycleNext {n : ℕ} (i : Fin n) :
    ringNext i = CycleIndex.next i := by
  apply Fin.ext
  rw [CycleIndex.val_next]
  unfold ringNext
  split <;> simp_all

end Support

open CycleIndex

namespace Multigraph

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E)

set_option linter.unusedSectionVars false

/-- A cycle with attached leaves, allowing isolated vertices and arbitrary
multiplicities of the support edges. -/
structure CycleLeafChart (n : ℕ) where
  core : Fin n ↪ V
  length_ge : 3 ≤ n
  adj_core : ∀ i j, G.Adj (core i) (core j) ↔ j = next i ∨ i = next j
  edge_meets_core : ∀ e, ∃ i, G.Incident (core i) e
  leaf_unique : ∀ x, (∀ i, x ≠ core i) → ∀ y z, G.Adj x y → G.Adj x z → y = z

variable {G} {n : ℕ} (C : G.CycleLeafChart n)

private theorem incident_core_only {e : E} {i : Fin n}
    (hs : G.src e = C.core i) (hd : ∀ j, G.dst e ≠ C.core j) (j : Fin n) :
    G.Incident (C.core j) e ↔ j = i := by
  unfold Incident
  rw [hs]
  exact ⟨fun h => h.elim (fun h => (C.core.injective h).symm) (fun h => (hd j h).elim),
    fun h => Or.inl (congrArg C.core h.symm)⟩

private theorem incident_core_only' {e : E} {i : Fin n}
    (hs : ∀ j, G.src e ≠ C.core j) (hd : G.dst e = C.core i) (j : Fin n) :
    G.Incident (C.core j) e ↔ j = i := by
  unfold Incident
  rw [hd]
  exact ⟨fun h => h.elim (fun h => (hs j h).elim) (fun h => (C.core.injective h).symm),
    fun h => Or.inr (congrArg C.core h.symm)⟩

private theorem incident_core_either {e : E} {i j : Fin n}
    (hs : G.src e = C.core i) (hd : G.dst e = C.core j) (k : Fin n) :
    G.Incident (C.core k) e ↔ k = i ∨ k = j := by
  unfold Incident
  rw [hs,hd]
  exact ⟨fun h => h.elim (fun h => Or.inl (C.core.injective h).symm)
      (fun h => Or.inr (C.core.injective h).symm),
    fun h => h.elim (fun h => Or.inl (congrArg C.core h.symm))
      (fun h => Or.inr (congrArg C.core h.symm))⟩

theorem CycleLeafChart.exists_mark (e : E) :
    ∃ mark : CycleModel.Mark n, ∀ i, mark.Has i ↔ G.Incident (C.core i) e := by
  classical
  by_cases hs : ∃ i, G.src e = C.core i
  · obtain ⟨i,hi⟩ := hs
    by_cases hd : ∃ j, G.dst e = C.core j
    · obtain ⟨j,hj⟩ := hd
      have hAdj : G.Adj (C.core i) (C.core j) := by
        simpa only [hi,hj] using G.adj_src_dst e
      rcases (C.adj_core i j).mp hAdj with h | h
      · refine ⟨⟨i,true⟩, fun k => ?_⟩
        simp [CycleModel.Mark.Has, incident_core_either C hi hj, h]
      · refine ⟨⟨j,true⟩, fun k => ?_⟩
        simp [CycleModel.Mark.Has, incident_core_either C hi hj, h, or_comm]
    · refine ⟨⟨i,false⟩, fun j => ?_⟩
      have hd' (j : Fin n) : G.dst e ≠ C.core j := fun h => hd ⟨j,h⟩
      simp [CycleModel.Mark.Has, incident_core_only C hi hd']
  · obtain ⟨i,hi⟩ := C.edge_meets_core e
    rcases hi with hi | hi
    · exact (hs ⟨i,hi⟩).elim
    · refine ⟨⟨i,false⟩, fun j => ?_⟩
      have hs' (j : Fin n) : G.src e ≠ C.core j := fun h => hs ⟨j,h⟩
      simp [CycleModel.Mark.Has, incident_core_only' C hs' hi]

/-- One mark for each actual copy, including distinct marks indexed by
parallel copies when their values coincide. -/
noncomputable def CycleLeafChart.mark (e : E) : CycleModel.Mark n :=
  Classical.choose (C.exists_mark e)

theorem CycleLeafChart.has_mark_iff_incident (e : E) (i : Fin n) :
    (C.mark e).Has i ↔ G.Incident (C.core i) e :=
  Classical.choose_spec (C.exists_mark e) i

theorem CycleLeafChart.inArc_iff (e : E) (i : Fin n) :
    CycleModel.InArc C.mark i e ↔ G.Incident (C.core i) e ∧ G.Incident (C.core (next i)) e := by
  rw [← C.has_mark_iff_incident e i, ← C.has_mark_iff_incident e (next i)]
  unfold CycleModel.InArc CycleModel.Mark.Has
  constructor
  · rintro ⟨h,ha⟩
    exact ⟨Or.inl h.symm, Or.inr ⟨ha,congrArg next h.symm⟩⟩
  · rintro ⟨hi,hj⟩
    have hNext : next i ≠ i := next_ne_self ((by decide : 2 ≤ 3).trans C.length_ge) i
    rcases hi with hi | ⟨_,hi⟩
    · rcases hj with hj | ⟨ha,_⟩
      · exact (hNext (hj.trans hi.symm)).elim
      · exact ⟨hi.symm,ha⟩
    · rcases hj with hj | ⟨_,hj⟩
      · exact (next_next_ne_self C.length_ge (C.mark e).root ((congrArg next hi).symm.trans hj)).elim
      · exact (hNext (hj.trans hi.symm)).elim

private theorem incident_eq_either {e : E} {x y z : V}
    (hx : G.Incident x e) (hy : G.Incident y e) (hne : x ≠ y) (hz : G.Incident z e) :
    z = x ∨ z = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (hx.symm.trans hy)).elim
  · exact hz.elim (fun hz => Or.inl (hz.symm.trans hx)) (fun hz => Or.inr (hz.symm.trans hy))
  · exact hz.elim (fun hz => Or.inr (hz.symm.trans hy)) (fun hz => Or.inl (hz.symm.trans hx))
  · exact (hne (hx.symm.trans hy)).elim

private theorem incident_has_projection {e : E} {x : V} (hx : G.Incident x e) :
    ∃ i, (C.mark e).Has i ∧ (x = C.core i ∨ ((∀ k, x ≠ C.core k) ∧ G.Adj x (C.core i))) := by
  classical
  by_cases h : ∃ i, x = C.core i
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,(C.has_mark_iff_incident e i).mpr (hi ▸ hx),Or.inl hi⟩
  · obtain ⟨i,hi⟩ := C.edge_meets_core e
    have h' (i : Fin n) : x ≠ C.core i := fun he => h ⟨i,he⟩
    exact ⟨i,(C.has_mark_iff_incident e i).mpr hi,Or.inr ⟨h',e,hx,hi,h' i⟩⟩

private theorem near_of_adj_core {i j : Fin n} (h : G.Adj (C.core i) (C.core j)) :
    CycleModel.Near i j := by
  rcases (C.adj_core i j).mp h with h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (by rw [h,prev_next]))

private theorem equal_or_adj_of_near {i j : Fin n} (h : CycleModel.Near i j) :
    C.core i = C.core j ∨ G.Adj (C.core i) (C.core j) := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr ((C.adj_core i j).mpr (Or.inr (by rw [h,next_prev])))
  · exact Or.inr ((C.adj_core i j).mpr (Or.inl h))

private theorem near_of_endpoint_projections {i j : Fin n} {x y : V}
    (hx : x = C.core i ∨ ((∀ k, x ≠ C.core k) ∧ G.Adj x (C.core i)))
    (hy : y = C.core j ∨ ((∀ k, y ≠ C.core k) ∧ G.Adj y (C.core j)))
    (hr : x = y ∨ G.Adj x y) : CycleModel.Near i j := by
  rcases hx with hx | ⟨hx,hxi⟩ <;> rcases hy with hy | ⟨hy,hyj⟩
  · subst x y
    exact hr.elim (fun h => Or.inl (C.core.injective h).symm) (near_of_adj_core C)
  · subst x
    rcases hr with h | h
    · exact (hy i h.symm).elim
    · exact Or.inl (C.core.injective (C.leaf_unique y hy (C.core j) (C.core i) hyj (G.adj_symm h)))
  · subst y
    rcases hr with h | h
    · exact (hx j h).elim
    · exact Or.inl (C.core.injective (C.leaf_unique x hx (C.core j) (C.core i) h hxi))
  · rcases hr with rfl | ⟨e,he₁,he₂,hne⟩
    · exact Or.inl (C.core.injective (C.leaf_unique x hx (C.core j) (C.core i) hyj hxi))
    · obtain ⟨k,hk⟩ := C.edge_meets_core e
      rcases incident_eq_either he₁ he₂ hne hk with h | h
      · exact (hx k h.symm).elim
      · exact (hy k h.symm).elim

/-- Projection preserves the entire conflict relation of the edge copies. -/
theorem CycleLeafChart.conflict_iff (e f : E) :
    G.Conflict e f ↔ CycleModel.Conflict (C.mark e) (C.mark f) := by
  constructor
  · rintro ⟨x,y,hx,hy,hr⟩
    obtain ⟨i,hi,hxi⟩ := incident_has_projection C hx
    obtain ⟨j,hj,hyj⟩ := incident_has_projection C hy
    exact ⟨i,j,hi,hj,near_of_endpoint_projections C hxi hyj hr⟩
  · rintro ⟨i,j,hi,hj,hNear⟩
    exact ⟨C.core i,C.core j,(C.has_mark_iff_incident e i).mp hi,
      (C.has_mark_iff_incident f j).mp hj,equal_or_adj_of_near C hNear⟩

section FiniteEdges

variable [Fintype E]

/-- Every edge copy appears exactly once in the list used by the marked model. -/
noncomputable def allEdges (E : Type v) [Fintype E] : List E := Finset.univ.toList

@[simp] theorem mem_allEdges (e : E) : e ∈ allEdges E := by
  simp [allEdges]

theorem allEdges_nodup : (allEdges E).Nodup :=
  Finset.nodup_toList _

theorem CycleLeafChart.arc_multiplicity_pos (i : Fin n) :
    0 < CycleModel.multiplicity C.mark (allEdges E) i := by
  have hAdj := (C.adj_core i (next i)).mpr (Or.inl rfl)
  obtain ⟨e,he₁,he₂,_⟩ := hAdj
  exact CycleModel.tally_pos.mpr ⟨e,mem_allEdges e,(C.inArc_iff e i).mpr ⟨he₁,he₂⟩⟩

theorem CycleLeafChart.mark_degree_eq (i : Fin n) :
    CycleModel.degree C.mark (allEdges E) i = G.degree (C.core i) := by
  classical
  have hTally : CycleModel.degree C.mark (allEdges E) i =
      CycleModel.tally (allEdges E) (G.Incident (C.core i)) :=
    CycleModel.tally_congr _ (fun e _ => C.has_mark_iff_incident e i)
  rw [hTally]
  let l := CycleModel.select (allEdges E) (G.Incident (C.core i))
  have hEq : l.toFinset = G.star (C.core i) := by
    ext e
    simp [l]
  have hn : l.Nodup := CycleModel.select_nodup (allEdges_nodup (E := E)) _
  change l.length = (G.star (C.core i)).card
  rw [← List.toFinset_card_of_nodup hn,hEq]

theorem CycleLeafChart.strongColoring_of_marked {q : ℕ}
    (h : RelationColoring.Colorable (fun e f => CycleModel.Conflict (C.mark e) (C.mark f))
      (allEdges E) q) : G.StrongColoring q := by
  obtain ⟨c,hc,hp⟩ := h
  refine ⟨fun e => ⟨c e,hc e (mem_allEdges e)⟩,?_⟩
  intro e f hne hconf heq
  exact hp e (mem_allEdges e) f (mem_allEdges f) hne ((C.conflict_iff e f).mp hconf)
    (congrArg Fin.val heq)

/-- The marked-cycle coloring gives the bound for every multigraph realized
by a cycle with attached leaves. -/
theorem strongColoring_of_cycleLeafChart (C : G.CycleLeafChart n) {D : ℕ}
    (hD : 3 ≤ D) (hDegree : ∀ x, G.degree x ≤ D) :
    G.StrongColoring (3 * D - 2) := by
  apply C.strongColoring_of_marked
  exact CycleModel.colorable C.mark (allEdges E) C.length_ge allEdges_nodup
    C.arc_multiplicity_pos hD (fun i => C.mark_degree_eq i ▸ hDegree (C.core i))

end FiniteEdges

end Multigraph

end OuterplanarStrong
