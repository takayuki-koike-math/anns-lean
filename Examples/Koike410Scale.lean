import ANNSUedaBridge.Koike410Divisor

set_option autoImplicit false
open Set Filter Function TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.Plurisubharmonic
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterV.Affine
open scoped Topology ContDiff

noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] {A : Atlas X} {B : Atlas Y}
    {J : Type} {L : HolBundle.Object A 1} {D : Presentation B J L}
    {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection)

variable {C : Type} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    {e : Y → C} {r : C → ℝ} (he : Topology.IsEmbedding e) (hc : InfinityCharts D e r)

example : ∃ f : Y → ℝ, B.PshOn (Plane.ofReal f) univ ∧
    (∀ t : ℝ, IsCompact {y | f y ≤ t}) ∧ ReciprocalOrder e r f := by
  obtain ⟨f,hf,h⟩ := (theorem_4_10_divisor g hg ht hn he hc).1
  exact ⟨f,hf.psh,hf.proper,h⟩

example (V : Set C) (ho : IsOpen V) (hz : (range e)ᶜ ⊆ V)
    (u : Y → ℝ) (hu : B.PshOn (Plane.ofReal u) (e ⁻¹' V))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ U : Set C, IsOpen U ∧ (range e)ᶜ ⊆ U ∧
        ∀ y, e y ∈ U → |u y| * r (e y) ≤ ε) :
    ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
      ∃ a : ℝ, ∀ y, e y ∈ W → u y = a :=
  (theorem_4_10_divisor g hg ht hn he hc).2.1 V ho hz u hu hs

example (h : n = 1) :
    (∃ f, B.RealCOn ∞ f univ ∧ B.StrictPshOn (Plane.ofReal f) univ ∧
      (∀ a : ℝ, IsCompact {y | f y ≤ a}) ∧ ReciprocalOrder e r f) ∧ SteinSpace B.object := by
  obtain ⟨⟨f,hf,hs,hp,hi⟩,hst⟩ := (theorem_4_10_divisor g hg ht hn he hc).2.2.1 h
  exact ⟨⟨f,hs,hp,hf.proper,hi⟩,hst⟩

example (h : 2 ≤ n) : ¬ ∃ f, B.StrictPshOn (Plane.ofReal f) univ :=
  (theorem_4_10_divisor g hg ht hn he hc).2.2.2 h
end

#print axioms ANNS.ChapterV.Affine.InfinityCharts
#print axioms ANNS.ChapterV.Affine.ReciprocalOrder
#print axioms ANNS.ChapterV.Affine.LittleOAtInfinity
#print axioms ANNS.ChapterV.Affine.InfinityCharts.estimates
#print axioms ANNS.ChapterV.Affine.InfinityCharts.at_point
#print axioms ANNS.ChapterV.Affine.InfinityCharts.order
#print axioms ANNS.ChapterV.Affine.InfinityCharts.below
#print axioms ANNS.ChapterV.Affine.InfinityCharts.constant
#print axioms ANNS.ChapterV.Affine.theorem_4_10_divisor
