module

public import ANNS.ChapterIII.PointLiftLocal

/-! # ANNS III.2.71–72. Universal point blow-ups of arbitrary reduced complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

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

open Atlas ChartModel

theorem point_universal (p : D) :
    BlowsUp (vanishing (model D) {p}) (centered p).morphism := by
  have a := point_over (centered p)
  have s : AnalyticSubset (model D) {p} := a.analytic
  have e := support_vanishing s
  apply Descent.universal_at_center (by rw [e]; exact a)
  · apply PointPrincipal.invertible (centered p) (m := 1) _ e (theorem_2_163 a.target s)
    apply PointPrincipal.full_maximal
    rw [pow_one,point_stalk]
  intro S f h hi x hx
  rw [e] at hx
  exact local_at_center h f hx hi

theorem on_domain (n : ℕ) (D : Opens (H (n+1))) (p : D) : HasPoint (model D) p :=
  ⟨_,(centered p).morphism,point_over _,point_universal p⟩

/-- The point is only required to be non-isolated. No global embedding
or bound on the local embedding dimension is used. -/
theorem point (h : IsComplexSpace R) (hr : Reduced R) (hd : Dense ({x} : Set R.space)ᶜ) :
    HasPoint R x := point_from_domains on_domain h hr hd

theorem singular (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R) :
    HasPoint R x := point_at_singular on_domain h hr hx

theorem singular_step (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ Reduction.singular R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π (Reduction.singular R) 1 ∧ Over π {x} ∧ BlowsUp (vanishing R {x}) π := by
  obtain ⟨T,π,a,b⟩ := singular h hr hx
  exact ⟨T,π,.single (.universal a (point_smooth h x) b) (singleton_subset_iff.mpr hx),a,b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
