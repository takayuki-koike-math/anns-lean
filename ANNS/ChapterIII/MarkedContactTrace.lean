module

public import ANNS.ChapterIII.MarkedCoefficientTrace
public import ANNS.ChapterIII.ClosedSmoothLocus
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # ANNS III.2.71–72. The ambient marked locus is exactly the image from the lower dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
theorem smooth_image (M : FiniteIdeal R) {W : Set M.ideal.object.space}
    (u : Smooth M.ideal.object W) : Smooth R (M.ideal.inclusionMap.val.base '' W) := by
  refine ⟨IdealComparison.image_analytic M.ideal W M.finite u.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨d,hd⟩ := u.2 x hx
  exact ⟨d,(SmoothLocus.closed_iff M.ideal W x).mpr hd⟩

namespace Route.Follow
variable (w : Contact h A n M) (p : r.Follow M 1 N) (f : r.Follow A (n+1) D)
    (v : r.Follow (A.coefficient h n) (factorial (n+1)) E)

include w p f

theorem contact_at : Contact (r.manifold h) D n N := by
  rw [Nat.add_comm n 1] at f
  obtain ⟨N',p',e⟩ := f.contact w
  rwa [p'.unique p] at e

theorem inside_trace : locus D.ideal (n+1) ⊆ N.ideal.support := by
  rw [Nat.add_comm n 1]
  exact (contact_at w p f).subset

include v

theorem coefficient_image :
    N.ideal.inclusionMap.val.base '' locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) =
      locus D.ideal (n+1) := by
  rw [p.coefficient_on h w.toSimpleEquation f v,Set.image_preimage_eq_of_subset]
  rw [N.ideal.inclusion_range]
  exact inside_trace w p f

theorem coefficient_centres {W : Set N.ideal.object.space} (hw : Smooth N.ideal.object W) :
    AlongCenter (E.pull N.ideal.inclusionMap).ideal W (factorial (n+1)) ↔
      AlongCenter D.ideal (N.ideal.inclusionMap.val.base '' W) (n+1) := by
  have K := (contact_at w p f).toSimpleEquation.manifold (r.manifold h)
  rw [centre_iff K (E.pull _).finite hw,centre_iff (r.manifold h) D.finite (smooth_image N hw),
    p.coefficient_on h w.toSimpleEquation f v,image_subset_iff]

theorem coefficient_empty :
    locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) = ∅ ↔
      locus D.ideal (n+1) = ∅ := by
  rw [← coefficient_image w p f v,image_eq_empty]

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
