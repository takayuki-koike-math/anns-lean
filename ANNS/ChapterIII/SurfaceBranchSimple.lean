module

public import ANNS.ChapterIII.SurfaceBranchBlowdown

/-! # ANNS III.2.71–72. Point blowups preserve simple normal crossings on surfaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent

theorem support_of_invertible (h : IsComplexManifold R) (hi : Modules.Invertible I.asModule) :
    Codimension.Hypersurface R I.support := by
  obtain ⟨D,hD,rfl⟩ := (invertible_iff_cartier.mp hi).exists
  rw [Twist.support_weil h hD]
  exact support_hypersurface h ((effective_compare h D).mp hD)

theorem hypersurface_pull (a : Over π E) (g : IsComplexManifold T)
    (hw : Codimension.Hypersurface R W) : Codimension.Hypersurface T (π.val.base ⁻¹' W) := by
  have hv := invertible_hypersurface hw
  have hf := finite_vanishing a.target hw.2.1
  have hd := (nonzero_of_invertible hv).dense hw.1 hf
  have hi : Modules.Invertible (extendIdeal π (vanishing R W)).asModule := by
    apply invertible_of_principal_stalks g (extend_finite _ hf)
    · rw [extend_support]
      exact a.dense_preimage hd
    intro z
    obtain ⟨u,_,he⟩ := (invertible_iff_local.mp hv).germs (π.val.base z)
    exact principal_extended π z ⟨⟨u,he⟩⟩
  have h := support_of_invertible g hi
  rwa [extend_support,support_vanishing hw.2.1] at h

theorem blowdown_simple (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : Simple R W) : Simple (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) :=
  simple_of_points (hypersurface_pull (blowdown_over h hp) (PointBlowup.manifold h hp).1 hw.1.1)
    (blowdown_simple_at h hp hw.1.1.2.1 (fun _ => of_simple hw))

theorem PointSequence.simple (a : PointSequence I π n) (hw : Simple R W) :
    Simple T (π.val.base ⁻¹' W) := by
  induction a with
  | stop _ _ => exact hw
  | next h hp _ _ ih => exact ih (blowdown_simple h hp hw)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
