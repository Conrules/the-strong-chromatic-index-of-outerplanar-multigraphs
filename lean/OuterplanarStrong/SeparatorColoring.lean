import OuterplanarStrong.ReductionPieces

namespace OuterplanarStrong.Multigraph

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E)

def boundaryEdge (U : Set V) (e : E) : Prop :=
  ∃ x ∈ U, G.Incident x e

def sideEdge (U : Set V) (side : V → Bool) (b : Bool) (e : E) : Prop :=
  G.boundaryEdge U e ∨ ∃ x, G.Incident x e ∧ side x = b

def Separates (U : Set V) (side : V → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → x ∉ U → y ∉ U → side x = side y

def BoundaryClique (U : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → x = y ∨ G.Adj x y

private theorem outside_of_not_boundary {U : Set V} {e : E} (he : ¬ G.boundaryEdge U e)
    {x : V} (hx : G.Incident x e) : x ∉ U :=
  fun h => he ⟨x, h, hx⟩

private theorem edge_labels_agree {U : Set V} {side : V → Bool} (sep : G.Separates U side)
    {e : E} (he : ¬ G.boundaryEdge U e) {x y : V} (hx : G.Incident x e) (hy : G.Incident y e) :
    side x = side y := by
  by_cases h : x = y
  · exact congrArg side h
  · exact sep ⟨e, hx, hy, h⟩ (G.outside_of_not_boundary he hx) (G.outside_of_not_boundary he hy)

private theorem label_of_sideEdge {U : Set V} {side : V → Bool} (sep : G.Separates U side)
    {e : E} {b : Bool} (h : G.sideEdge U side b e) (he : ¬ G.boundaryEdge U e)
    {x : V} (hx : G.Incident x e) : side x = b := by
  obtain ⟨y, hy, hb⟩ := h.resolve_left he
  exact (G.edge_labels_agree sep he hx hy).trans hb

/-- Conflict witnesses between edges in a piece can be found within that
piece, including witnesses between two boundary edges. -/
theorem conflict_restrict_side {U : Set V} {side : V → Bool} (sep : G.Separates U side)
    (clique : G.BoundaryClique U) {b : Bool} {e f : {t : E // G.sideEdge U side b t}}
    (h : G.Conflict e f) : (G.restrict (G.sideEdge U side b)).Conflict e f := by
  classical
  by_cases he : G.boundaryEdge U e
  · by_cases hf : G.boundaryEdge U f
    · obtain ⟨x, hx, hex⟩ := he
      obtain ⟨y, hy, hfy⟩ := hf
      refine ⟨x, y, hex, hfy, ?_⟩
      rcases clique hx hy with eq | ⟨g, gx, gy, gne⟩
      · exact Or.inl eq
      · exact Or.inr ⟨⟨g, Or.inl ⟨x, hx, gx⟩⟩, gx, gy, gne⟩
    · obtain ⟨x, y, hx, hy, hxy | ⟨g, gx, gy, gne⟩⟩ := h
      · exact ⟨x, y, hx, hy, Or.inl hxy⟩
      · have hby := G.label_of_sideEdge sep f.property hf hy
        exact ⟨x, y, hx, hy, Or.inr ⟨⟨g, Or.inr ⟨y, gy, hby⟩⟩, gx, gy, gne⟩⟩
  · obtain ⟨x, y, hx, hy, hxy | ⟨g, gx, gy, gne⟩⟩ := h
    · exact ⟨x, y, hx, hy, Or.inl hxy⟩
    · have hbx := G.label_of_sideEdge sep e.property he hx
      exact ⟨x, y, hx, hy, Or.inr ⟨⟨g, Or.inr ⟨x, gx, hbx⟩⟩, gx, gy, gne⟩⟩

private theorem common_side_of_conflict {U : Set V} {side : V → Bool}
    (sep : G.Separates U side) {e f : E} (h : G.Conflict e f) :
    ∃ b, G.sideEdge U side b e ∧ G.sideEdge U side b f := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  by_cases he : G.boundaryEdge U e
  · exact ⟨side y, Or.inl he, Or.inr ⟨y, hy, rfl⟩⟩
  by_cases hf : G.boundaryEdge U f
  · exact ⟨side x, Or.inr ⟨x, hx, rfl⟩, Or.inl hf⟩
  have eq : side y = side x := hxy.elim (fun eq => congrArg side eq.symm) (fun adj =>
    (sep adj (G.outside_of_not_boundary he hx) (G.outside_of_not_boundary hf hy)).symm)
  exact ⟨side x, Or.inr ⟨x, hx, rfl⟩, Or.inr ⟨y, hy, eq⟩⟩

private theorem boundary_of_in_both {U : Set V} {side : V → Bool} (sep : G.Separates U side)
    {e : E} (h0 : G.sideEdge U side false e) (h1 : G.sideEdge U side true e) :
    G.boundaryEdge U e := by
  by_contra he
  have a := G.label_of_sideEdge sep h0 he (x := G.src e) (Or.inl rfl)
  have b := G.label_of_sideEdge sep h1 he (x := G.src e) (Or.inl rfl)
  exact Bool.false_ne_true (a.symm.trans b)

/-- Glue two strong colorings by agreeing on all the boundary edge colors.
The boundary edge colors are pairwise distinct, so a palette permutation
aligns the two colorings. -/
theorem strongColoring_glue [Finite E] {U : Set V} {side : V → Bool}
    (sep : G.Separates U side) (clique : G.BoundaryClique U) {K : ℕ}
    (h : ∀ b, (G.restrict (G.sideEdge U side b)).StrongColoring K) : G.StrongColoring K := by
  classical
  choose c proper using h
  let boundaryColor (b : Bool) (e : {e : E // G.boundaryEdge U e}) : Fin K :=
    c b ⟨e.val, Or.inl e.property⟩
  have inj (b : Bool) : Function.Injective (boundaryColor b) := by
    intro e f eq
    apply Subtype.ext
    by_contra ne
    obtain ⟨x, hx, hex⟩ := e.property
    obtain ⟨y, hy, hfy⟩ := f.property
    have conf : G.Conflict e f := ⟨x, y, hex, hfy, clique hx hy⟩
    exact proper b ⟨e.val, Or.inl e.property⟩ ⟨f.val, Or.inl f.property⟩
      (fun he => ne (congrArg (fun z : {t : E // G.sideEdge U side b t} => z.val) he))
      (G.conflict_restrict_side sep clique conf) eq
  obtain ⟨σ, align⟩ := Equiv.Perm.exists_extending_pair (boundaryColor true) (boundaryColor false)
    (inj true) (inj false)
  have other (e : E) (he : ¬ G.sideEdge U side false e) : G.sideEdge U side true e := by
    refine Or.inr ⟨G.src e, Or.inl rfl, ?_⟩
    cases hs : side (G.src e)
    · exact (he (Or.inr ⟨G.src e, Or.inl rfl, hs⟩)).elim
    · rfl
  let combined (e : E) : Fin K :=
    if he : G.sideEdge U side false e then c false ⟨e, he⟩ else σ (c true ⟨e, other e he⟩)
  have combined_left (e : E) (he : G.sideEdge U side false e) :
      combined e = c false ⟨e, he⟩ := by
    simp only [combined, dif_pos he]
  have combined_right (e : E) (he : G.sideEdge U side true e) :
      combined e = σ (c true ⟨e, he⟩) := by
    by_cases h0 : G.sideEdge U side false e
    · rw [combined_left e h0]
      exact (align ⟨e, G.boundary_of_in_both sep h0 he⟩).symm
    · simp only [combined, dif_neg h0]
  refine ⟨combined, fun e f ne conf => ?_⟩
  obtain ⟨b, he, hf⟩ := G.common_side_of_conflict sep conf
  have hdiff := proper b ⟨e, he⟩ ⟨f, hf⟩ (fun h => ne (congrArg Subtype.val h))
    (G.conflict_restrict_side sep clique conf)
  cases b
  · simpa only [combined_left e he, combined_left f hf] using hdiff
  · simpa only [combined_right e he, combined_right f hf] using σ.injective.ne hdiff

theorem singleton_boundary (x : V) : G.BoundaryClique ({x} : Set V) := by
  intro u v hu hv
  exact Or.inl ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)

theorem adjacent_boundary {x y : V} (adj : G.Adj x y) : G.BoundaryClique ({x, y} : Set V) := by
  intro u v hu hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr adj
  · exact Or.inr (G.adj_symm adj)
  · exact Or.inl rfl

theorem exists_missing_sideEdge {U : Set V} {side : V → Bool} {b : Bool} {x y : V}
    (hx : x ∉ U) (hy : y ∉ U) (sx : side x = !b) (sy : side y = !b) (adj : G.Adj x y) :
    ∃ e, ¬ G.sideEdge U side b e := by
  obtain ⟨e, ex, ey, hxy⟩ := adj
  refine ⟨e, ?_⟩
  rintro (⟨z, hz, ez⟩ | ⟨z, ez, hz⟩)
  · rcases G.incident_eq_either ex ey hxy ez with rfl | rfl
    · exact hx hz
    · exact hy hz
  · rcases G.incident_eq_either ex ey hxy ez with rfl | rfl
    · cases b <;> simp_all
    · cases b <;> simp_all

end OuterplanarStrong.Multigraph
