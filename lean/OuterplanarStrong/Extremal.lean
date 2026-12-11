import OuterplanarStrong.Contract
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

open scoped BigOperators
open Finset

namespace OuterplanarStrong
namespace Extremal

variable {V I : Type*}

/-- An indexed support edge together with an index within its parallel bundle. -/
def bundles (a b : I → V) (hne : ∀ i, a i ≠ b i) (m : I → ℕ) :
    Multigraph V (Σ i : I, Fin (m i)) :=
  ⟨fun e => a e.1, fun e => b e.1, fun e => hne e.1⟩

def bundleAdj (a b : I → V) (x y : V) : Prop :=
  ∃ i, (a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x)

theorem adj_of_bundleAdj {a b : I → V} (hne : ∀ i, a i ≠ b i) {m : I → ℕ}
    (hm : ∀ i, 0 < m i) {x y : V} (h : bundleAdj a b x y) :
    (bundles a b hne m).Adj x y := by
  obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · exact (bundles a b hne m).adj_src_dst ⟨i, ⟨0, hm i⟩⟩
  · exact (bundles a b hne m).adj_symm ((bundles a b hne m).adj_src_dst ⟨i, ⟨0, hm i⟩⟩)

theorem bundleAdj_of_adj {a b : I → V} {hne : ∀ i, a i ≠ b i} {m : I → ℕ}
    {x y : V} (h : (bundles a b hne m).Adj x y) : bundleAdj a b x y := by
  obtain ⟨e, hx, hy, hxy⟩ := h
  refine ⟨e.1, ?_⟩
  dsimp [Multigraph.Incident,bundles] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hxy (hx.symm.trans hy)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hy,hx⟩
  · exact (hxy (hx.symm.trans hy)).elim

theorem degree_bundles [Fintype I] [DecidableEq V] (a b : I → V) (hne : ∀ i, a i ≠ b i)
    (m : I → ℕ) (x : V) :
    (bundles a b hne m).degree x =
      ∑ i : I, if a i = x ∨ b i = x then m i else 0 := by
  classical
  let G := bundles a b hne m
  change (G.star x).card = _
  have he : (G.star x).card =
      ∑ e : (Σ i : I, Fin (m i)), if G.Incident x e then (1 : ℕ) else 0 := by
    simp [Multigraph.star]
  rw [he,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [G,bundles,Multigraph.Incident]
  split <;> simp

def start6 : Fin 6 → Fin 6 := ![0,1,2,3,0,1]
def finish6 : Fin 6 → Fin 6 := ![1,2,3,0,4,5]
def place6 : Fin 6 → Fin 6 := ![0,2,4,5,1,3]

theorem place6_inj : Function.Injective place6 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem loopless6 (i : Fin 6) : start6 i ≠ finish6 i := by
  fin_cases i <;> decide

def weight6 (D : ℕ) (i : Fin 6) : ℕ :=
  ![1,1,D-1,1,D-2,D-2] i

def graph6 (D : ℕ) : Multigraph (Fin 6) (Σ i : Fin 6, Fin (weight6 D i)) :=
  bundles start6 finish6 loopless6 (weight6 D)

theorem crosses_flip_left (a b c d : ℕ) :
    Support.Crosses a b c d ↔ Support.Crosses b a c d := by
  simp only [Support.Crosses,min_comm a b,max_comm a b]

theorem crosses_flip_right (a b c d : ℕ) :
    Support.Crosses a b c d ↔ Support.Crosses a b d c := by
  simp only [Support.Crosses,min_comm c d,max_comm c d]

theorem outerplanar_bundles {I : Type*} {n : ℕ} (a b : I → V) (hne : ∀ i, a i ≠ b i)
    (m : I → ℕ) (p : V ↪ Fin n)
    (hNC : ∀ i j, ¬ Support.Crosses (p (a i)).val (p (b i)).val
      (p (a j)).val (p (b j)).val) :
    Support.Outerplanar (bundles a b hne m).support := by
  refine ⟨n,p,?_⟩
  intro u v x y h₁ h₂
  obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := bundleAdj_of_adj h₁
  all_goals obtain ⟨j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := bundleAdj_of_adj h₂
  · exact hNC i j
  · exact fun h => hNC i j ((crosses_flip_right _ _ _ _).mp h)
  · exact fun h => hNC i j ((crosses_flip_left _ _ _ _).mp h)
  · exact fun h => hNC i j ((crosses_flip_left _ _ _ _).mp
      ((crosses_flip_right _ _ _ _).mp h))

theorem graph6_outerplanar (D : ℕ) : Support.Outerplanar (graph6 D).support := by
  apply outerplanar_bundles start6 finish6 loopless6 _ ⟨place6,place6_inj⟩
  intro i j
  unfold Support.Crosses
  fin_cases i <;> fin_cases j <;> decide

theorem weight6_pos {D : ℕ} (hD : 3 ≤ D) (i : Fin 6) : 0 < weight6 D i := by
  fin_cases i <;> simp [weight6] <;> omega

theorem graph6_degree_le {D : ℕ} (hD : 3 ≤ D) (x : Fin 6) :
    (graph6 D).degree x ≤ D := by
  rw [graph6, degree_bundles]
  fin_cases x <;> simp [Fin.sum_univ_succ, start6, finish6, weight6] <;> omega

theorem graph6_degree_exact {D : ℕ} (hD : 3 ≤ D) (x : Fin 6) :
    (graph6 D).degree x = if x.val < 4 then D else D - 2 := by
  rw [graph6, degree_bundles]
  fin_cases x <;> simp [Fin.sum_univ_succ, start6, finish6, weight6] <;> omega

theorem graph6_bipartite (D : ℕ) :
    ∃ side : Fin 6 → Bool, ∀ x y, (graph6 D).Adj x y → side x ≠ side y := by
  let side : Fin 6 → Bool := ![false,true,false,true,true,false]
  have ht (i : Fin 6) : side (start6 i) ≠ side (finish6 i) := by
    fin_cases i <;> decide
  refine ⟨side, ?_⟩
  intro x y h
  obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := bundleAdj_of_adj h
  · exact ht i
  · exact Ne.symm (ht i)

theorem graph6_edge_count {D : ℕ} (hD : 3 ≤ D) :
    Fintype.card (Σ i : Fin 6, Fin (weight6 D i)) = 3 * D - 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fin.sum_univ_succ,weight6]
  omega

def BundleEnds (a b : I → V) (i : I) (x : V) : Prop := a i = x ∨ b i = x

theorem conflict_of_bundle_witness {a b : I → V} {hne : ∀ i, a i ≠ b i} {m : I → ℕ}
    (hm : ∀ i, 0 < m i) {e f : Σ i : I, Fin (m i)}
    (h : ∃ x y, BundleEnds a b e.1 x ∧ BundleEnds a b f.1 y ∧
      (x = y ∨ bundleAdj a b x y)) :
    (bundles a b hne m).Conflict e f := by
  obtain ⟨x,y,hx,hy,h⟩ := h
  exact ⟨x,y,hx,hy,h.imp_right (adj_of_bundleAdj hne hm)⟩

theorem six_bundle_clique (i j : Fin 6) :
    ∃ x y : Fin 6, BundleEnds start6 finish6 i x ∧ BundleEnds start6 finish6 j y ∧
      (x = y ∨ bundleAdj start6 finish6 x y) := by
  have test : ∀ i j : Fin 6, ∃ x y : Fin 6,
      (start6 i = x ∨ finish6 i = x) ∧ (start6 j = y ∨ finish6 j = y) ∧
      (x = y ∨ ∃ l : Fin 6, (start6 l = x ∧ finish6 l = y) ∨
        (start6 l = y ∧ finish6 l = x)) := by decide
  exact test i j

theorem graph6_clique {D : ℕ} (hD : 3 ≤ D) (e f : Σ i : Fin 6, Fin (weight6 D i)) :
    (graph6 D).Conflict e f :=
  conflict_of_bundle_witness (weight6_pos hD) (six_bundle_clique e.1 f.1)

theorem attains_six {D : ℕ} (hD : 3 ≤ D) : Attained D (3*D-2) := by
  let G := graph6 D
  have hCard := graph6_edge_count hD
  refine ⟨Fin 6, _, inferInstance, inferInstance, G, graph6_outerplanar D,
    graph6_degree_le hD, ?_, ?_⟩
  · rw [← hCard]
    exact G.strongColoring_card
  · intro p hp
    simpa only [hCard] using
      G.card_le_of_pairwise_conflict (fun e f _ => graph6_clique hD e f) hp

def start5 : Fin 5 → Fin 5 := id
def finish5 (i : Fin 5) : Fin 5 := i + 1

theorem loopless5 (i : Fin 5) : start5 i ≠ finish5 i := by
  fin_cases i <;> decide

theorem attains_two : Attained 2 5 := by
  let G := bundles start5 finish5 loopless5 (fun _ => 1)
  have hCard : Fintype.card (Σ _ : Fin 5, Fin 1) = 5 := by decide
  refine ⟨Fin 5, _, inferInstance, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · apply outerplanar_bundles start5 finish5 loopless5 _ (Function.Embedding.refl (Fin 5))
    intro i j
    unfold Support.Crosses
    fin_cases i <;> fin_cases j <;> decide
  · intro x
    rw [degree_bundles]
    fin_cases x <;> decide
  · simpa only [hCard] using G.strongColoring_card
  · intro p hp
    have test : ∀ i j : Fin 5, ∃ x y : Fin 5,
        (start5 i = x ∨ finish5 i = x) ∧ (start5 j = y ∨ finish5 j = y) ∧
        (x = y ∨ ∃ l : Fin 5, (start5 l = x ∧ finish5 l = y) ∨
          (start5 l = y ∧ finish5 l = x)) := by decide
    simpa only [hCard] using G.card_le_of_pairwise_conflict
      (fun e f _ => conflict_of_bundle_witness (fun _ => Nat.zero_lt_one) (test e.1 f.1)) hp

theorem attains_one : Attained 1 1 := by
  let G : Multigraph (Fin 2) (Fin 1) := ⟨fun _ => 0,fun _ => 1,fun _ => by decide⟩
  refine ⟨Fin 2, Fin 1, inferInstance, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · refine ⟨2,Function.Embedding.refl _,?_⟩
    intro a b c d _ _
    unfold Support.Crosses
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  · intro x
    exact (Finset.card_le_univ (G.star x)).trans_eq (Fintype.card_fin _)
  · simpa only [Fintype.card_fin] using G.strongColoring_card
  · intro p hp
    simpa only [Fintype.card_fin] using
      G.card_le_of_pairwise_conflict (fun e f h => (h (Subsingleton.elim _ _)).elim) hp

theorem attains_zero : Attained 0 0 := by
  let G : Multigraph (Fin 0) (Fin 0) := ⟨id,id,fun e => Fin.elim0 e⟩
  refine ⟨Fin 0, Fin 0, inferInstance, inferInstance, G, ?_, fun x => Fin.elim0 x, ?_, ?_⟩
  · exact ⟨0,Function.Embedding.refl _, fun {u} => Fin.elim0 u⟩
  · simpa only [Fintype.card_fin] using G.strongColoring_card
  · exact fun p _ => Nat.zero_le p

theorem attains_extremalValue (D : ℕ) : Attained D (extremalValue D) := by
  rcases D with _ | _ | _ | d
  · exact attains_zero
  · exact attains_one
  · exact attains_two
  · exact attains_six (by omega)

theorem old_bound_lt {D : ℕ} (hD : 5 ≤ D) :
    max (3*D-3) (5*D/2) < 3*D-2 := by
  rw [max_lt_iff]
  omega

theorem old_bound_eq_extremalValue {D : ℕ} (h₂ : 2 ≤ D) (h₄ : D ≤ 4) :
    max (3*D-3) (5*D/2) = extremalValue D := by
  have h : D = 2 ∨ D = 3 ∨ D = 4 := by omega
  rcases h with rfl | rfl | rfl <;> decide

theorem counterexample_to_old_bound {D : ℕ} (hD : 5 ≤ D) :
    ¬ (graph6 D).StrongColoring (max (3*D-3) (5*D/2)) := by
  intro h
  have h₃ : 3 ≤ D := by omega
  have hc := (graph6 D).card_le_of_pairwise_conflict
    (fun e f _ => graph6_clique h₃ e f) h
  rw [graph6_edge_count h₃] at hc
  exact (not_le_of_gt (old_bound_lt hD)) hc

end Extremal
end OuterplanarStrong
