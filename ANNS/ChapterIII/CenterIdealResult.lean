module

public import ANNS.ChapterIII.CenterIdealNeighborhood

/-! # ANNS III.2.71–72. Formula (168) from normal initial forms or reductions of powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open PointPrincipal

variable {K : Set R.space}
open SurfaceDescent (bad bad_closed)

theorem smooth_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I)
    (hs : ∀ x ∈ K ∩ I.support, ∃ n, SmoothLocus.At R I.support x n)
    (ht : ∀ x ∈ K ∩ I.support, ∃ m, Test I I.support x m) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        Stage π (Resolution.restrict I U).support ∧
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil a.smooth D) := by
  obtain ⟨U,hu,T,π,b,a⟩ := neighborhood h hi.1 (hn.dense h hi.1) hs ht
  exact ⟨U,hu,T,π,a,b,a.formula_168⟩

theorem radical_neighborhood (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ)
    (hs : ∀ x ∈ K ∩ I.support, ∃ n, SmoothLocus.At R I.support x n)
    (hr : ∀ x ∈ K ∩ I.support, (I.atPoint x).IsRadical) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      Stage π (Resolution.restrict I U).support ∧ LogResolution (Resolution.restrict I U) π := by
  apply neighborhood h hi hd hs
  intro x hx
  refine ⟨1,Test.power ?_⟩
  rw [pow_one,nullstellensatz (example_2_31_i h) I hi,radical_stalk,(hr x hx).radical]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
