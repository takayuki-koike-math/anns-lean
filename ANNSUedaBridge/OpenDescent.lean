module

public import ANNSUedaBridge.PresentedPullback

/-! # ANNS IV.2.27. IV.1.40 and continuity by countable families of linear relations. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [FirstCountableTopology E]
    [ContinuousSMul ℝ E]
    {Y : Type*} [TopologicalSpace Y]

/-- A map descends continuously if its graph is covered by countably many
relations parametrized by Fréchet spaces. Only one relation with nonmeagre
first projection is needed, by I.6.47. -/
theorem Presented.descend {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {s : Set (E × F)} (h : Presented (E × F) s)
    (hm : ¬ IsMeagre (Prod.fst '' s)) {f : E → Y} {g : F → Y} (hg : Continuous g)
    (e : ∀ x y,(x,y) ∈ s → f x = g y) : Continuous f := by
  cases h with
  | image t =>
    let q := ((ContinuousLinearMap.fst ℂ E F).comp t).restrictScalars ℝ
    have hb : ¬ IsMeagre (Set.range q) := by
      refine fun z => hm (z.mono ?_)
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    have ha := (ANNS.FrechetOpen.isOpenMap_of_nonmeagre q hb).isQuotientMap q.continuous
      (ANNS.FrechetOpen.surjective_of_nonmeagre q hb)
    apply ha.continuous_iff.mpr
    rw [show f ∘ q = g ∘ Prod.snd ∘ t from funext fun x =>
      e (t x).1 (t x).2 (mem_range_self x)]
    exact hg.comp (continuous_snd.comp t.continuous)

theorem descend_countable [BaireSpace E] {ι : Type} [Countable ι]
    {F : ι → Type} [∀ i,AddCommGroup (F i)] [∀ i,Module ℂ (F i)]
    [∀ i,TopologicalSpace (F i)] {J : ι → Type} [∀ i,Countable (J i)]
    (s : ∀ i,J i → Set (E × F i)) (hs : ∀ i j,Presented (E × F i) (s i j))
    (hc : ∀ x,∃ i j y,(x,y) ∈ s i j) {f : E → Y} (g : ∀ i,F i → Y)
    (hg : ∀ i,Continuous (g i)) (e : ∀ i j x y,(x,y) ∈ s i j → f x = g i y) :
    Continuous f := by
  let V (a : Σ i,J i) := Prod.fst '' (s a.1 a.2)
  have hu : (⋃ a,V a) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,j,y,h⟩ := hc x
    exact mem_iUnion.mpr ⟨⟨i,j⟩,(x,y),h,rfl⟩
  have hb : ∃ a,¬ IsMeagre (V a) := by
    by_contra! h
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (hu ▸ isMeagre_iUnion h)
  obtain ⟨⟨i,j⟩,h⟩ := hb
  exact (hs i j).descend h (hg i) (e i j)

end
end ANNS.ChapterIV.JetTopology
