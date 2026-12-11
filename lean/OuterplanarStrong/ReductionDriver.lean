import OuterplanarStrong.Contract
import OuterplanarStrong.EarSplit
import OuterplanarStrong.LeafReduction
import OuterplanarStrong.LiftCoreSeparator
import OuterplanarStrong.CycleBridge
import OuterplanarStrong.SeparatorColoring

namespace OuterplanarStrong

universe u v

/-- The sharp palette bound for degree budgets at least three. The induction
first decreases the number of edge copies and then the number of core vertices. -/
theorem upper_ge_three {D : ℕ} (hD : 3 ≤ D) : UniversalBound.{u, v} D (3 * D - 2) := by
  classical
  let claim (m n : ℕ) : Prop :=
    ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] (G : Multigraph V E),
      Fintype.card E = m → Nat.card {x : V // G.CoreVertex x} = n →
      Support.Outerplanar G.support → (∀ x, G.degree x ≤ D) → G.StrongColoring (3 * D - 2)
  have allSizes : ∀ m n, claim m n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihₘ =>
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihₙ =>
        intro V E finiteV finiteE G edgeCount coreCount out cap
        have peel (h : G.Peelable (3 * D - 2)) : G.StrongColoring (3 * D - 2) := by
          obtain ⟨e, w, r, hl, hw, budget⟩ := h
          have small : Fintype.card {f : E // f ≠ e} < m :=
            edgeCount ▸ Fintype.card_subtype_lt (show ¬ e ≠ e from fun he => he rfl)
          apply G.leaf_color_extend hl hw budget
          exact ihₘ _ small _ (G.restrict (fun f => f ≠ e)) rfl rfl (G.outerplanar_restrict out)
            (fun x => (G.degree_restrict_le _ x).trans (cap x))
        have splice (S : Support.SeparatorOn G.support) : G.StrongColoring (3 * D - 2) := by
          apply G.strongColoring_glue S.separate S.clique
          intro b
          obtain ⟨x, y, xy, hx, hy, bx, by'⟩ := S.internal (!b)
          obtain ⟨e, he⟩ := G.exists_missing_sideEdge hx hy bx by' xy
          have small : Fintype.card {f : E // G.sideEdge S.boundary S.side b f} < m :=
            edgeCount ▸ Fintype.card_subtype_lt he
          exact ihₘ _ small _ (G.restrict (G.sideEdge S.boundary S.side b)) rfl rfl
            (G.outerplanar_restrict out) (fun x => (G.degree_restrict_le _ x).trans (cap x))
        rcases G.peel_or_core hD cap with h | ⟨meets, minCore⟩
        · exact peel h
        by_cases hasE : Nonempty E
        · obtain ⟨e⟩ := hasE
          have coreNonempty : Nonempty {x : V // G.CoreVertex x} := by
            rcases meets e with h | h
            · exact ⟨⟨G.src e, h⟩⟩
            · exact ⟨⟨G.dst e, h⟩⟩
          rcases Support.twoConnected_or_separator G.coreGraph coreNonempty minCore with connected | apart
          · have coreOut : Support.Outerplanar G.coreGraph := out.induce {x | G.CoreVertex x}
            rcases Support.boundary_decomposition coreOut connected with rim | chord | triangular
            · obtain ⟨k, hk, p, hp⟩ := rim
              exact G.strongColoring_of_cycleLeafChart (G.cycleLeafChart_of_core_rim hk p hp meets) hD cap
            · obtain ⟨S⟩ := chord
              obtain ⟨T⟩ := G.lift_core_separator S.toSeparatorOn
              exact splice T
            · obtain ⟨A⟩ := triangular
              rcases G.peel_or_triangleEar cap A with h | ear
              · exact peel h
              · obtain ⟨A'⟩ := ear
                have small : Nat.card {x : V ⊕ Bool // A'.split.CoreVertex x} < n :=
                  coreCount ▸ A'.core_card_split_lt
                apply A'.strongColoring_of_split
                exact ihₙ _ small A'.split edgeCount rfl (A'.outerplanar_split out)
                  (fun x => (A'.degree_split_le x).trans (cap (A'.collapse x)))
          · obtain ⟨S⟩ := apart
            obtain ⟨T⟩ := G.lift_core_separator S
            exact splice T
        · exact ⟨fun e => (hasE ⟨e⟩).elim, fun e => (hasE ⟨e⟩).elim⟩
  intro V E finiteV finiteE G out cap
  exact allSizes _ _ G rfl rfl out cap

end OuterplanarStrong
