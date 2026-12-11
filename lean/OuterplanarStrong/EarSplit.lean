import OuterplanarStrong.ReductionPieces
import OuterplanarStrong.SupportDecomposition

namespace OuterplanarStrong

namespace Multigraph

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E)

set_option linter.unusedSectionVars false

theorem adj_endpoints {a b : V} :
    G.Adj a b ↔ ∃ e, (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a) := by
  constructor
  · rintro ⟨e, aS | aT, bS | bT, ne⟩
    · exact (ne (aS.symm.trans bS)).elim
    · exact ⟨e, Or.inl ⟨aS, bT⟩⟩
    · exact ⟨e, Or.inr ⟨bS, aT⟩⟩
    · exact (ne (aT.symm.trans bT)).elim
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact G.adj_src_dst e
    · exact G.adj_symm (G.adj_src_dst e)

end Multigraph

namespace Support.TriangleEar

variable {V : Type u} {E : Type v} {G : Multigraph V E}
variable (A : Support.TriangleEar G.support)

def anchor (b : Bool) : V := if b then A.y else A.x

def collapse : V ⊕ Bool → V := Sum.elim id (fun _ => A.v)

variable [DecidableEq V]

def moveEnd (w z : V) : V ⊕ Bool := if w = A.v then Sum.inr (decide (z = A.y)) else Sum.inl w

@[simp] theorem collapse_moveEnd (w z : V) : A.collapse (A.moveEnd w z) = w := by
  by_cases h : w = A.v <;> simp [collapse, moveEnd, h]

/-- Keep every copy. The edges at the ear move to two fresh pendant vertices,
one for each of the two neighbors of the ear. -/
def split : Multigraph (V ⊕ Bool) E where
  src e := A.moveEnd (G.src e) (G.dst e)
  dst e := A.moveEnd (G.dst e) (G.src e)
  loopless e := fun h => G.loopless e (by simpa using congrArg A.collapse h)

theorem incident_collapse {w : V ⊕ Bool} {e : E} (hw : A.split.Incident w e) :
    G.Incident (A.collapse w) e := by
  rcases hw with hw | hw
  · exact Or.inl (by simpa only [split, collapse_moveEnd] using congrArg A.collapse hw)
  · exact Or.inr (by simpa only [split, collapse_moveEnd] using congrArg A.collapse hw)

theorem adj_collapse {w z : V ⊕ Bool} (adj : A.split.Adj w z) :
    G.Adj (A.collapse w) (A.collapse z) := by
  obtain ⟨e, h | h⟩ := A.split.adj_endpoints.mp adj
  · exact G.adj_endpoints.mpr ⟨e, Or.inl ⟨by
      simpa only [split, collapse_moveEnd] using congrArg A.collapse h.1, by
      simpa only [split, collapse_moveEnd] using congrArg A.collapse h.2⟩⟩
  · exact G.adj_endpoints.mpr ⟨e, Or.inr ⟨by
      simpa only [split, collapse_moveEnd] using congrArg A.collapse h.1, by
      simpa only [split, collapse_moveEnd] using congrArg A.collapse h.2⟩⟩

@[simp] theorem incident_inl_iff {w : V} {e : E} :
    A.split.Incident (Sum.inl w) e ↔ G.Incident w e ∧ w ≠ A.v := by
  constructor
  · intro h
    refine ⟨A.incident_collapse h, ?_⟩
    rcases h with h | h
    · by_cases eq : G.src e = A.v
      · simp [split, moveEnd, eq] at h
      · have hv : G.src e = w := by simpa [split, moveEnd, eq] using h
        exact fun ew => eq (hv.trans ew)
    · by_cases eq : G.dst e = A.v
      · simp [split, moveEnd, eq] at h
      · have hv : G.dst e = w := by simpa [split, moveEnd, eq] using h
        exact fun ew => eq (hv.trans ew)
  · rintro ⟨h | h, ne⟩
    · exact Or.inl (by simp [split, moveEnd, h, ne])
    · exact Or.inr (by simp [split, moveEnd, h, ne])

theorem adj_inl_of_old {w z : V} (adj : G.Adj w z) (hw : w ≠ A.v) (hz : z ≠ A.v) :
    A.split.Adj (Sum.inl w) (Sum.inl z) := by
  obtain ⟨e, ew, ez, ne⟩ := adj
  exact ⟨e, A.incident_inl_iff.mpr ⟨ew, hw⟩, A.incident_inl_iff.mpr ⟨ez, hz⟩,
    fun eq => ne (Sum.inl.inj eq)⟩

private theorem anchor_of_new_end {w z a : V} {b : Bool}
    (hadj : G.Adj w z) (h₁ : A.moveEnd w z = Sum.inr b) (h₂ : A.moveEnd z w = Sum.inl a) :
    a = A.anchor b := by
  have wv : w = A.v := by
    by_contra h
    simp [moveEnd, h] at h₁
  subst w
  have nz : z ≠ A.v := (G.adj_ne hadj).symm
  have az : z = a := by simpa [moveEnd, nz] using h₂
  have which : decide (z = A.y) = b := by simpa [moveEnd] using h₁
  rcases A.neighbors (show G.support.Adj A.v z from hadj) with hx | hy
  · have hxy := A.xy.ne
    have htag : b = false := by simpa [hx, hxy] using which.symm
    simpa [anchor, htag, hx] using az.symm
  · have htag : b = true := by simpa [hy] using which.symm
    simpa [anchor, htag, hy] using az.symm

theorem adj_clone_anchor {b : Bool} {a : V} (h : A.split.Adj (Sum.inr b) (Sum.inl a)) :
    a = A.anchor b := by
  obtain ⟨e, h | h⟩ := A.split.adj_endpoints.mp h
  · exact A.anchor_of_new_end (G.adj_src_dst e) h.1 h.2
  · exact A.anchor_of_new_end (G.adj_symm (G.adj_src_dst e)) h.2 h.1

theorem clone_has_only_anchor {b : Bool} {w : V ⊕ Bool} (h : A.split.Adj (Sum.inr b) w) :
    w = Sum.inl (A.anchor b) := by
  cases w with
  | inl a => exact congrArg Sum.inl (A.adj_clone_anchor h)
  | inr c => exact (G.not_adj_self A.v (A.adj_collapse h)).elim

theorem clone_not_core (b : Bool) : ¬ A.split.CoreVertex (Sum.inr b) := by
  rintro ⟨x, y, ne, hx, hy⟩
  exact ne ((A.clone_has_only_anchor hx).trans (A.clone_has_only_anchor hy).symm)

private theorem no_inl_ear_adj {z : V ⊕ Bool} : ¬ A.split.Adj (Sum.inl A.v) z := by
  rintro ⟨e, h, _, _⟩
  exact (A.incident_inl_iff.mp h).2 rfl

private theorem incident_anchor_of_incident_ear {e : E} (he : G.Incident A.v e) :
    ∃ a, (a = A.x ∨ a = A.y) ∧ A.split.Incident (Sum.inl a) e := by
  obtain ⟨a, ha, adj⟩ := G.incident_other he
  exact ⟨a, A.neighbors adj, A.incident_inl_iff.mpr ⟨ha, (G.adj_ne adj).symm⟩⟩

private theorem anchor_conflict {x y : V} {e f : E}
    (hx : x = A.x ∨ x = A.y) (hy : y = A.x ∨ y = A.y)
    (ie : A.split.Incident (Sum.inl x) e) (if' : A.split.Incident (Sum.inl y) f) :
    A.split.Conflict e f := by
  refine ⟨Sum.inl x, Sum.inl y, ie, if', ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (A.adj_inl_of_old A.xy A.vx.ne.symm A.vy.ne.symm)
  · exact Or.inr (A.adj_inl_of_old (G.adj_symm A.xy) A.vy.ne.symm A.vx.ne.symm)
  · exact Or.inl rfl

private theorem conflict_at_ear {e f : E} {y : V}
    (he : G.Incident A.v e) (hf : G.Incident y f) (link : A.v = y ∨ G.Adj A.v y) :
    A.split.Conflict e f := by
  obtain ⟨x, hx, ex⟩ := A.incident_anchor_of_incident_ear he
  rcases link with rfl | adj
  · obtain ⟨z, hz, fz⟩ := A.incident_anchor_of_incident_ear hf
    exact A.anchor_conflict hx hz ex fz
  · exact A.anchor_conflict hx (A.neighbors adj) ex
      (A.incident_inl_iff.mpr ⟨hf, (G.adj_ne adj).symm⟩)

/-- Ear splitting retains every original conflict, which allows the new
edge coloring to be transferred along the unchanged copy type. -/
theorem conflict_after_split {e f : E} (h : G.Conflict e f) : A.split.Conflict e f := by
  obtain ⟨x, y, hx, hy, link⟩ := h
  by_cases xv : x = A.v
  · subst x
    exact A.conflict_at_ear hx hy link
  by_cases yv : y = A.v
  · subst y
    exact A.split.conflict_symm (A.conflict_at_ear hy hx
      (link.elim (fun eq => Or.inl eq.symm) (fun adj => Or.inr (G.adj_symm adj))))
  exact ⟨Sum.inl x, Sum.inl y, A.incident_inl_iff.mpr ⟨hx, xv⟩,
    A.incident_inl_iff.mpr ⟨hy, yv⟩,
    link.elim (fun eq => Or.inl (congrArg Sum.inl eq)) (fun adj => Or.inr (A.adj_inl_of_old adj xv yv))⟩

theorem strongColoring_of_split {K : ℕ} (h : A.split.StrongColoring K) : G.StrongColoring K := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun e f ne conf => hc e f ne (A.conflict_after_split conf)⟩

theorem degree_split_le [Fintype E] (w : V ⊕ Bool) : A.split.degree w ≤ G.degree (A.collapse w) := by
  unfold Multigraph.degree
  exact Finset.card_le_card fun e he => G.mem_star.mpr (A.incident_collapse (A.split.mem_star.mp he))

private theorem collapse_inj_neighbors {a : V} {x y : V ⊕ Bool}
    (hx : A.split.Adj (Sum.inl a) x) (hy : A.split.Adj (Sum.inl a) y)
    (eq : A.collapse x = A.collapse y) : x = y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl eq
    | inr b => exact (A.no_inl_ear_adj (show A.split.Adj (Sum.inl A.v) (Sum.inl a) from
        (show x = A.v from eq) ▸ A.split.adj_symm hx)).elim
  | inr b =>
    cases y with
    | inl y => exact (A.no_inl_ear_adj (show A.split.Adj (Sum.inl A.v) (Sum.inl a) from
        (show y = A.v from eq.symm) ▸ A.split.adj_symm hy)).elim
    | inr c =>
      have hba := A.adj_clone_anchor (A.split.adj_symm hx)
      have hca := A.adj_clone_anchor (A.split.adj_symm hy)
      have hab := hba.symm.trans hca
      have bc : b = c := by
        have ne := A.xy.ne
        cases b <;> cases c <;> simp [anchor, ne, ne.symm] at hab ⊢
      exact congrArg Sum.inr bc

theorem core_split_collapse {w : V ⊕ Bool} (hw : A.split.CoreVertex w) :
    G.CoreVertex (A.collapse w) ∧ A.collapse w ≠ A.v := by
  cases w with
  | inr b => exact (A.clone_not_core b hw).elim
  | inl a =>
    obtain ⟨x, y, hne, hx, hy⟩ := hw
    refine ⟨⟨A.collapse x, A.collapse y, fun eq => hne (A.collapse_inj_neighbors hx hy eq),
      A.adj_collapse hx, A.adj_collapse hy⟩, ?_⟩
    intro eq
    change a = A.v at eq
    exact A.no_inl_ear_adj (eq ▸ hx)

theorem core_card_split_lt [Finite V] :
    Nat.card {w : V ⊕ Bool // A.split.CoreVertex w} < Nat.card {w : V // G.CoreVertex w} := by
  classical
  let f (x : {w : V ⊕ Bool // A.split.CoreVertex w}) : {w : V // G.CoreVertex w} :=
    ⟨A.collapse x.val, (A.core_split_collapse x.property).1⟩
  have inject : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ eq
    cases x with
    | inr b => exact (A.clone_not_core b hx).elim
    | inl a =>
      cases y with
      | inr b => exact (A.clone_not_core b hy).elim
      | inl b =>
        have ab : a = b := congrArg Subtype.val eq
        subst b
        rfl
  have hv : G.CoreVertex A.v := ⟨A.x, A.y, A.xy.ne, A.vx, A.vy⟩
  let v0 : {w : V // G.CoreVertex w} := ⟨A.v, hv⟩
  have notSurj : ¬ Function.Surjective f := by
    intro surj
    obtain ⟨x, hx⟩ := surj v0
    exact (A.core_split_collapse x.property).2 (congrArg Subtype.val hx)
  let _ : Fintype {w : V ⊕ Bool // A.split.CoreVertex w} := Fintype.ofFinite _
  let _ : Fintype {w : V // G.CoreVertex w} := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f inject notSurj

private theorem anchor_injective : Function.Injective A.anchor := by
  intro b c eq
  have xy := A.xy.ne
  cases b <;> cases c <;> simp [anchor, xy, xy.symm] at eq ⊢

private def spacedChart {n : ℕ} (p : V ↪ Fin n) : (V ⊕ Bool) ↪ Fin (2 * n) where
  toFun := fun w => match w with
    | Sum.inl a => ⟨2 * (p a).val, by have := (p a).isLt; omega⟩
    | Sum.inr b => ⟨2 * (p (A.anchor b)).val + 1, by have := (p (A.anchor b)).isLt; omega⟩
  inj' := by
    intro x y eq
    have vals := congrArg Fin.val eq
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        change 2 * (p a).val = 2 * (p b).val at vals
        exact congrArg Sum.inl (p.injective (Fin.ext (by omega)))
      | inr b =>
        change 2 * (p a).val = 2 * (p (A.anchor b)).val + 1 at vals
        omega
    | inr a =>
      cases y with
      | inl b =>
        change 2 * (p (A.anchor a)).val + 1 = 2 * (p b).val at vals
        omega
      | inr b =>
        change 2 * (p (A.anchor a)).val + 1 = 2 * (p (A.anchor b)).val + 1 at vals
        exact congrArg Sum.inr (A.anchor_injective (p.injective (Fin.ext (by omega))))

private theorem crosses_doubled (a b c d : ℕ) :
    Crosses (2 * a) (2 * b) (2 * c) (2 * d) ↔ Crosses a b c d := by
  unfold Crosses
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    simp only [Nat.min_def, Nat.max_def, ab, cd, show 2 * a ≤ 2 * b ↔ a ≤ b by omega,
      show 2 * c ≤ 2 * d ↔ c ≤ d by omega, if_true, if_false] <;> omega

private theorem not_crosses_consecutive {a b c d : ℕ}
    (h : a + 1 = b ∨ b + 1 = a) : ¬ Crosses a b c d := by
  unfold Crosses
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    simp only [Nat.min_def, Nat.max_def, ab, cd, if_true, if_false] <;> omega

private theorem crosses_comm {a b c d : ℕ} : Crosses a b c d ↔ Crosses c d a b := by
  exact or_comm

private theorem split_chart_edge {n : ℕ} (p : V ↪ Fin n) {u v : V ⊕ Bool}
    (adj : A.split.Adj u v) :
    (∃ a b : V, u = Sum.inl a ∧ v = Sum.inl b ∧ G.Adj a b) ∨
    (A.spacedChart p u).val + 1 = (A.spacedChart p v).val ∨
    (A.spacedChart p v).val + 1 = (A.spacedChart p u).val := by
  cases u with
  | inl a =>
    cases v with
    | inl b => exact Or.inl ⟨a, b, rfl, rfl, A.adj_collapse adj⟩
    | inr b =>
      have eq := A.adj_clone_anchor (A.split.adj_symm adj)
      exact Or.inr (Or.inl (by subst a; rfl))
  | inr a =>
    have eq := A.clone_has_only_anchor adj
    exact Or.inr (Or.inr (by subst v; rfl))

/-- Moving the two bundles to pendant vertices preserves outerplanarity:
insert each new leaf immediately after its own anchor in the placement. -/
theorem outerplanar_split (out : Outerplanar G.support) : Outerplanar A.split.support := by
  obtain ⟨n, p, nc⟩ := out
  refine ⟨2 * n, A.spacedChart p, ?_⟩
  intro u v x y uv xy cross
  rcases A.split_chart_edge p uv with oldUV | adjacentUV
  · rcases A.split_chart_edge p xy with oldXY | adjacentXY
    · obtain ⟨a, b, rfl, rfl, ab⟩ := oldUV
      obtain ⟨c, d, rfl, rfl, cd⟩ := oldXY
      exact nc ab cd ((crosses_doubled _ _ _ _).mp cross)
    · exact not_crosses_consecutive adjacentXY (crosses_comm.mp cross)
  · exact not_crosses_consecutive adjacentUV cross

end Support.TriangleEar

end OuterplanarStrong
