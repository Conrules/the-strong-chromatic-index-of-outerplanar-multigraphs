import OuterplanarStrong.Basic
import OuterplanarStrong.SupportEmbedding

namespace OuterplanarStrong

universe u v

def extremalValue : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | d + 3 => 3 * (d + 3) - 2

def UniversalBound (D q : ℕ) : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] (G : Multigraph V E),
    Support.Outerplanar G.support → (∀ x, G.degree x ≤ D) → G.StrongColoring q

def Attained (D q : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Multigraph V E),
    Support.Outerplanar G.support ∧ (∀ x, G.degree x ≤ D) ∧ G.StrongColoring q ∧
      ∀ p, G.StrongColoring p → q ≤ p

end OuterplanarStrong
