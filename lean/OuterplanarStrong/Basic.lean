import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace OuterplanarStrong

universe u v

/-- A finite edge type indexes copies individually, including parallel copies. -/
structure Multigraph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

namespace Multigraph

variable {V : Type u} {E : Type v} (G : Multigraph V E)

def Incident (x : V) (e : E) : Prop :=
  G.src e = x ∨ G.dst e = x

def Adj (x y : V) : Prop :=
  ∃ e, G.Incident x e ∧ G.Incident y e ∧ x ≠ y

theorem adj_symm {x y : V} (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e, hx, hy, hxy⟩ := h
  exact ⟨e, hy, hx, hxy.symm⟩

@[simp] theorem not_adj_self (x : V) : ¬ G.Adj x x := by
  rintro ⟨_, _, _, h⟩
  exact h rfl

def support : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨G.not_adj_self⟩

theorem adj_src_dst (e : E) : G.Adj (G.src e) (G.dst e) :=
  ⟨e, Or.inl rfl, Or.inr rfl, G.loopless e⟩

def Conflict (e f : E) : Prop :=
  ∃ x y, G.Incident x e ∧ G.Incident y f ∧ (x = y ∨ G.Adj x y)

theorem conflict_symm {e f : E} (h : G.Conflict e f) : G.Conflict f e := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  exact ⟨y, x, hy, hx, hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr (G.adj_symm h))⟩

@[simp] theorem conflict_self (e : E) : G.Conflict e e :=
  ⟨G.src e, G.src e, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

noncomputable def star [Fintype E] (x : V) : Finset E := by
  classical
  exact Finset.univ.filter (G.Incident x)

@[simp] theorem mem_star [Fintype E] {x : V} {e : E} :
    e ∈ G.star x ↔ G.Incident x e := by
  classical
  simp [star]

noncomputable def degree [Fintype E] (x : V) : ℕ :=
  (G.star x).card

def StrongColoring (q : ℕ) : Prop :=
  ∃ c : E → Fin q, ∀ e f, e ≠ f → G.Conflict e f → c e ≠ c f

theorem strongColoring_mono {p q : ℕ} (hpq : p ≤ q) (h : G.StrongColoring p) :
    G.StrongColoring q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun e => ⟨(c e).val, (c e).isLt.trans_le hpq⟩,
    fun e f hef hconf heq => hc e f hef hconf (Fin.ext (congrArg (fun i : Fin q => i.val) heq))⟩

theorem strongColoring_card [Fintype E] : G.StrongColoring (Fintype.card E) :=
  ⟨Fintype.equivFin E, fun _ _ h _ => (Fintype.equivFin E).injective.ne h⟩

theorem card_le_of_pairwise_conflict [Fintype E] {q : ℕ}
    (hclique : ∀ e f, e ≠ f → G.Conflict e f) (h : G.StrongColoring q) :
    Fintype.card E ≤ q := by
  classical
  obtain ⟨c, hc⟩ := h
  have hinj : Function.Injective c := by
    intro e f hcf
    by_contra hef
    exact hc e f hef (hclique e f hef) hcf
  simpa using Fintype.card_le_of_injective c hinj

/-- Restrict the edge-copy type while retaining the vertex type. -/
def restrict (P : E → Prop) : Multigraph V {e : E // P e} where
  src e := G.src e
  dst e := G.dst e
  loopless e := G.loopless e

theorem conflict_of_restrict {P : E → Prop} {e f : {e : E // P e}}
    (h : (G.restrict P).Conflict e f) : G.Conflict e f := by
  obtain ⟨x, y, hx, hy, hr⟩ := h
  refine ⟨x, y, hx, hy, ?_⟩
  rcases hr with heq | ⟨a, ha, hb, hab⟩
  · exact Or.inl heq
  · exact Or.inr ⟨a, ha, hb, hab⟩

end Multigraph
end OuterplanarStrong
