module

public import ANNS.ChapterIII.SurfaceFrameGerm

/-! # ANNS III.2.71–72. Complex linear derivations on analytic germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
open Oka (HolGerm)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace GermDer

theorem add (v : V) (a b : HolGerm V) : dir v (a+b) = dir v a + dir v b := by
  have he : (a+b).val = (↑(a.representative + b.representative) : Germ (𝓝 (0 : V)) ℂ) := by
    change a.val + b.val = (↑a.representative : Germ (𝓝 (0 : V)) ℂ) + ↑b.representative
    rw [a.representative_germ,b.representative_germ]
  apply Subtype.ext
  change (dir v (a+b)).val = (dir v a).val + (dir v b).val
  rw [read v he,rep,rep]
  apply Germ.coe_eq.mpr
  filter_upwards [a.representative_analytic.eventually_analyticAt,
    b.representative_analytic.eventually_analyticAt] with z ha hb
  exact DFunLike.congr_fun (fderiv_add ha.differentiableAt hb.differentiableAt) v

theorem mul (v : V) (a b : HolGerm V) : dir v (a*b) = a * dir v b + b * dir v a := by
  have he : (a*b).val = (↑(a.representative * b.representative) : Germ (𝓝 (0 : V)) ℂ) := by
    change a.val * b.val = (↑a.representative : Germ (𝓝 (0 : V)) ℂ) * ↑b.representative
    rw [a.representative_germ,b.representative_germ]
  apply Subtype.ext
  change (dir v (a*b)).val = a.val * (dir v b).val + b.val * (dir v a).val
  rw [read v he,rep,rep,← a.representative_germ,← b.representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [a.representative_analytic.eventually_analyticAt,
    b.representative_analytic.eventually_analyticAt] with z ha hb
  exact DFunLike.congr_fun (fderiv_mul ha.differentiableAt hb.differentiableAt) v

def direction (v : V) : FieldDer (scalar V) where
  op :=
    { toFun := dir v
      map_zero' := by simpa only [map_zero] using constant v 0
      map_add' := add v }
  leibniz := mul v
  constant := constant v

theorem linear (v : V) (L : V →L[ℂ] ℂ) {a : HolGerm V}
    (he : a.val = (L : Germ (𝓝 (0 : V)) ℂ)) :
    direction v a = scalar V (L v) := by
  apply Subtype.ext
  change (dir v a).val = _
  rw [read v he]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => DFunLike.congr_fun L.fderiv v

end GermDer

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
