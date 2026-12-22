module

public import ANNS.ChapterIII.CenterIdealRegular

/-! # ANNS III.2.71–72. Log resolution in a neighborhood from stalk conditions on an arbitrary set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

/-- No compactness assumption on K and no uniform bound on the local exponents.
Only the points of the support in K need be tested. -/
theorem neighborhood (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ)
    (hs : ∀ x ∈ K ∩ I.support, ∃ n, SmoothLocus.At R I.support x n)
    (ht : ∀ x ∈ K ∩ I.support, ∃ m, Test I I.support x m) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      Stage π (Resolution.restrict I U).support ∧ LogResolution (Resolution.restrict I U) π := by
  obtain ⟨V,hv,hs'⟩ := open_support (analytic_support I hi) hs
  let i := inclusion R V
  let J := extendIdeal i I
  have hj : LocallyFinitelyGenerated J.asModule := extend_finite i hi
  have he : J.support = i.val.base ⁻¹' I.support := extend_support i I
  have k := OpenRestriction.manifold i h
  obtain ⟨T,π,a,_⟩ := step k (Z := J.support) (he.symm ▸ hs')
    (by rw [he]; exact dense_open i hd)
  have hk : K ⊆ i.val.base '' good J π := by
    intro x hx
    let y : (R.restrict V).space := ⟨x,hv hx⟩
    refine ⟨y,test_good (I := J) (x := y) k a ?_,rfl⟩
    intro hy
    have hy' : y ∈ i.val.base ⁻¹' I.support := by rwa [← he]
    obtain ⟨m,hm⟩ := ht (i.val.base y) ⟨hx,hy'⟩
    refine ⟨m,?_⟩
    rw [he]
    exact Test.on_open i (I := I) (Z := I.support) (y := y) hm
  obtain ⟨U,hu,j,hj',e,hw⟩ := shrink i _ (good_open hj a) hk
  have he' : extendIdeal j J = Resolution.restrict I U := by
    change extendIdeal j (extendIdeal i I) = _
    rw [← extend_comp,e]
  obtain ⟨L,q,b,g⟩ := log_over_open k hj a j hw
  rw [he'] at b g
  exact ⟨U,hu,_,q,b,g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
