import ANNS.ChapterIII.RiemannMapping

open Set Metric ANNS.ChapterIII Uniformization ComplexGeometry
open ComplexGeometry.Atlas ComplexGeometry.Tangent

example {U : Set ℂ} {a : ℂ} (ho : IsOpen U) (hs : IsSimplyConnected U)
    (ht : U ≠ univ) (ha : a ∈ U) :
    ∃ f g : ℂ → ℂ,Biholomorphic f g U (ball 0 1) ∧ f a = 0 :=
  riemann_mapping_at ho hs ht ha

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {F : X → ℂ}

example [SimplyConnectedSpace X] (b : A.Pure 1) (h : A.Regular line F)
    (hi : Function.Injective F) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) := plane_or_disk b h hi

example [T2Space X] [SimplyConnectedSpace X] (b : A.Pure 1) (hn : ¬CompactSpace X)
    {p : X} (P : Pole A p F) (hi : InjOn F {p}ᶜ) :
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) := P.classify b hn hi

example [T2Space X] [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {D : Surface A} {Y : D.Hilbert} (hY : Y ∈ D.exactSpace) (v : X → ℝ)
    (hv : D.Test v) : (inner ℂ hv.field Y).im = 0 :=
  (hv.inner_im Y).trans (Surface.closed hY hv)

#print axioms ANNS.ChapterIII.Uniformization.riemann_mapping_at
#print axioms ANNS.ChapterIII.Uniformization.Pole.classify
#print axioms ANNS.ChapterIII.Uniformization.Surface.project
#print axioms ANNS.ChapterIII.Uniformization.Surface.closed
