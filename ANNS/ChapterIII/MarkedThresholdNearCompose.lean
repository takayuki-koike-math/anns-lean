module

public import ANNS.ChapterIII.MarkedThresholdNear

/-! # ANNS III.2.71–72. Shrinking the base once to append a solution over the inverse image of a set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {F : σ → Set T.space} [Fintype σ]
variable {τ : Type} {G : τ → Set S.space} [Fintype τ]
    {h : Boundary D} {f : Boundary F} {g : Boundary G}
variable {K : Set R.space} {B : FiniteIdeal T} {r : Route π k}
variable {j : S ⟶ R} {q : L ⟶ S} {W : Set R.space}
variable {s : Route ρ d} {A' : FiniteIdeal R} {B' : FiniteIdeal T}
open OpenRestriction

theorem Near.prepend (p : r.Unrestricted) (t : r.Follow A m B) (w : Compatible r h f)
    (a : Near f B m (π.val.base ⁻¹' K)) : Near h A m K := by
  obtain ⟨V,d,hV,v⟩ := a
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hU : K ⊆ U := by
    rintro _ hx ⟨y,hy,rfl⟩
    exact hy (hV hx)
  obtain ⟨L,q,Y,s,l,e,z⟩ := Route.restrict_product h.manifold p (inclusion R U)
  have hw : range Y.lift.val.base ⊆ range (inclusion T V).val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨y,rfl⟩
    by_contra hh
    exact (q.val.base y).property ⟨_,hh,Y.point y⟩
  have b := v.smaller (h := f) _ _ hw
  refine ⟨U,k+d,hU,Resolves.prepend l (z t) (w.restrict Y e) ?_⟩
  rw [preimage_univ]
  exact b

theorem Near.log (v : Near h A 1 K) (a : Dense A.ideal.supportᶜ) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π := by
  obtain ⟨U,k,hU,t⟩ := v
  have d : Dense (A.pull (inclusion R U)).ideal.supportᶜ := by
    change Dense (extendIdeal _ A.ideal).supportᶜ
    rw [extend_support,← preimage_compl]
    exact a.preimage ((embedding (inclusion R U)).isOpenMap)
  obtain ⟨T,π,_,z⟩ := t.log d
  exact ⟨U,hU,T,π,z⟩


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
