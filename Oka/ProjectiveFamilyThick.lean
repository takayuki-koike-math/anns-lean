module

public import Oka.ProjectiveFamilyTorsion

/-! Dimensions in all degrees on the infinitesimal fibres of a jumping family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


theorem thick_zero (hd : D.Finite) (he : D.Nonempty) (p : Base) (m : ℕ) :
    actualThick plane family (J b D) 0 p (m+1) =
      (m+1) + if p = b then D.ncard - 1 else 0 := by
  have hc := coherent_J b D hd
  rw [actual_thick_formula plane family (J b D) 0 totalAtlas (regular_J b D) (supported_J b D) hc,
    rank_zero b D hd,mul_one,correction_one b D hd he,
    correction_zero plane family (J b D) 0 (excess_zero plane family (J b D) (regular_J b D) p)
      (Curve.coherent plane family (J b D) 0 totalAtlas (supported_J b D) hc), add_zero]

theorem thick_one (hd : D.Finite) (he : D.Nonempty) (p : Base) (m : ℕ) :
    actualThick plane family (J b D) 1 p (m+1) =
      if p = b then D.ncard - 1 else 0 := by
  have hc := coherent_J b D hd
  have hz := (excess_iff plane family (J b D) 1 totalAtlas (regular_J b D)
    (supported_J b D) hc p).mpr ((comparison_equiv plane family (J b D) 1 totalAtlas
      (regular_J b D) p).mp (base_change_higher b D hd 0 p))
  rw [actual_thick_formula plane family (J b D) 1 totalAtlas (regular_J b D) (supported_J b D) hc,
    rank_higher b D hd he,mul_zero,zero_add,correction_one b D hd he,
    correction_zero plane family (J b D) 2 hz
      (Curve.coherent plane family (J b D) 2 totalAtlas (supported_J b D) hc),add_zero]

theorem thick_higher (hd : D.Finite) (q : ℕ) (p : Base) (m : ℕ) :
    actualThick plane family (J b D) (q+2) p m = 0 := by
  have hc := coherent_J b D hd
  have h := jump_formula plane family (J b D) (q+2) totalAtlas (regular_J b D)
    (supported_J b D) hc p
  have h0 : numbers plane family (J b D) (q+2) p = 0 := H_higher b D hd q p
  rw [h0,eq_comm,Nat.add_eq_zero_iff,Nat.add_eq_zero_iff] at h
  rw [actual_thick_formula plane family (J b D) (q+2) totalAtlas (regular_J b D)
      (supported_J b D) hc,h.1.1,mul_zero,
    correction_zero plane family (J b D) (q+2) h.1.2
      (Curve.coherent plane family (J b D) (q+2) totalAtlas (supported_J b D) hc),
    correction_zero plane family (J b D) (q+2+1) h.2
      (Curve.coherent plane family (J b D) (q+2+1) totalAtlas (supported_J b D) hc)]

end Oka.Grauert.ProjectiveFamily
