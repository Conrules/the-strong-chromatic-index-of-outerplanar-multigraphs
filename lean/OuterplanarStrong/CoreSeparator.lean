import OuterplanarStrong.SupportDecomposition

namespace OuterplanarStrong.Support

universe u
variable {W : Type u}

/-- A clique boundary separates two sides with an edge in each side. -/
structure SeparatorOn (H : SimpleGraph W) where
  boundary : Set W
  side : W → Bool
  separate : ∀ ⦃x y⦄, H.Adj x y → x ∉ boundary → y ∉ boundary → side x = side y
  clique : ∀ ⦃x y⦄, x ∈ boundary → y ∈ boundary → x = y ∨ H.Adj x y
  internal : ∀ b : Bool, ∃ x y, H.Adj x y ∧ x ∉ boundary ∧ y ∉ boundary ∧
    side x = b ∧ side y = b

variable (H : SimpleGraph W)

private theorem separator_of_disconnected_induce (U : Set W)
    (hNonempty : Nonempty {x : W // x ∈ Uᶜ})
    (hDisconnected : ¬ (H.induce Uᶜ).Connected)
    (hClique : ∀ ⦃x y⦄, x ∈ U → y ∈ U → x = y ∨ H.Adj x y)
    (hNeighbor : ∀ x ∉ U, ∃ y ∉ U, H.Adj x y) :
    Nonempty (SeparatorOn H) := by
  classical
  let K := H.induce Uᶜ
  have hp : ∃ a b : {x : W // x ∈ Uᶜ}, ¬ K.Reachable a b := by
    by_contra! h
    exact hDisconnected { preconnected := h, nonempty := hNonempty }
  obtain ⟨a,b,hab⟩ := hp
  let side (x : W) := if hx : x ∉ U then decide (K.Reachable a ⟨x,hx⟩) else false
  have side_iff (x : W) (hx : x ∉ U) :
      side x = true ↔ K.Reachable a ⟨x,hx⟩ := by
    simp only [side,dif_pos hx,decide_eq_true_eq]
  have hs {x y : W} (hxy : H.Adj x y) (hx : x ∉ U) (hy : y ∉ U) : side x = side y := by
    apply Bool.eq_iff_iff.mpr
    rw [side_iff x hx,side_iff y hy]
    have hre : K.Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
      have h' : K.Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
      exact h'.reachable
    exact ⟨fun r => r.trans hre,fun r => r.trans hre.symm⟩
  refine ⟨⟨U,side,fun {_ _} h => hs h,fun {_ _} hx hy => hClique hx hy,?_⟩⟩
  intro t
  cases t
  · obtain ⟨y,hy,hAdj⟩ := hNeighbor b.val b.property
    have hfalse : side b.val = false := by
      have hne := mt (side_iff b.val b.property).mp hab
      cases ht : side b.val
      · rfl
      · exact (hne ht).elim
    exact ⟨b.val,y,hAdj,b.property,hy,hfalse,(hs hAdj b.property hy).symm.trans hfalse⟩
  · obtain ⟨y,hy,hAdj⟩ := hNeighbor a.val a.property
    have htrue : side a.val = true := (side_iff a.val a.property).mpr
      (SimpleGraph.Reachable.refl _)
    exact ⟨a.val,y,hAdj,a.property,hy,htrue,(hs hAdj a.property hy).symm.trans htrue⟩

/-- A nonempty finite simple graph of minimum degree at least two is
two-connected or admits a boundary of size at most one with internal edges
on each side. -/
theorem twoConnected_or_separator [Finite W] (hNonempty : Nonempty W)
    (hMin : ∀ r : W, ∃ x y : W, x ≠ y ∧ H.Adj r x ∧ H.Adj r y) :
    TwoConnected H ∨ Nonempty (SeparatorOn H) := by
  classical
  obtain ⟨v⟩ := hNonempty
  have hcard : 3 ≤ Nat.card W := by
    let : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card]
    obtain ⟨x,y,hxy,hvx,hvy⟩ := hMin v
    have hvx' : v ≠ x := hvx.ne
    have hvy' : v ≠ y := hvy.ne
    have hc : ({v,x,y} : Finset W).card = 3 := by
      have h : v ∉ ({x,y} : Finset W) := by simp [hvx',hvy']
      rw [Finset.card_insert_of_notMem h,Finset.card_pair hxy]
    rw [← hc]
    exact Finset.card_le_univ _
  by_cases hConn : H.Connected
  · by_cases hAll : ∀ r : W, (H.induce ({r}ᶜ : Set W)).Connected
    · exact Or.inl ⟨hcard,hConn,hAll⟩
    · obtain ⟨r,hr⟩ := Classical.not_forall.mp hAll
      obtain ⟨x,_,_,hrx,_⟩ := hMin r
      have hx : x ∉ ({r} : Set W) := by simpa using hrx.ne.symm
      refine Or.inr (separator_of_disconnected_induce H {r} ⟨⟨x,hx⟩⟩ hr ?_ ?_)
      · intro a b ha hb
        exact Or.inl ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
      · intro a _
        obtain ⟨b,c,hbc,hab,hac⟩ := hMin a
        by_cases hb : b = r
        · exact ⟨c, by simpa using ((hb ▸ hbc).symm : c ≠ r), hac⟩
        · exact ⟨b,by simpa using hb,hab⟩
  · have hD : ¬ (H.induce ((∅ : Set W)ᶜ)).Connected := by
      intro hc
      apply hConn
      refine { preconnected := ?_, nonempty := ⟨v⟩ }
      intro a b
      have ha : a ∈ ((∅ : Set W)ᶜ) := by simp
      have hb : b ∈ ((∅ : Set W)ᶜ) := by simp
      obtain ⟨p⟩ := hc.preconnected ⟨a,ha⟩ ⟨b,hb⟩
      let f : H.induce ((∅ : Set W)ᶜ) →g H := ⟨Subtype.val,fun hx => hx⟩
      exact ⟨p.map f⟩
    refine Or.inr (separator_of_disconnected_induce H ∅ ⟨⟨v,by simp⟩⟩ hD ?_ ?_)
    · intro x y hx _
      exact hx.elim
    · intro x _
      obtain ⟨y,_,_,hxy,_⟩ := hMin x
      exact ⟨y,by simp,hxy⟩

def EdgeSeparator.toSeparatorOn {H : SimpleGraph W} (S : EdgeSeparator H) : SeparatorOn H where
  boundary := {S.x,S.y}
  side := S.side
  separate := by
    intro a b hab ha hb
    have ha' : a ≠ S.x ∧ a ≠ S.y := by simpa using ha
    have hb' : b ≠ S.x ∧ b ≠ S.y := by simpa using hb
    exact S.separate hab ha'.1 ha'.2 hb'.1 hb'.2
  clique := by
    intro a b ha hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr S.xy
    · exact Or.inr S.xy.symm
    · exact Or.inl rfl
  internal := by
    intro t
    obtain ⟨a,b,hab,hax,hay,hbx,hby,ha,hb⟩ := S.internal t
    exact ⟨a,b,hab,by simp [hax,hay],by simp [hbx,hby],ha,hb⟩

end OuterplanarStrong.Support
