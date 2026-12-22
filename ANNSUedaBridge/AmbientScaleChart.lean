module

public import ANNSUedaBridge.AmbientScaleRadius

/-! # ANNS III.3.10. Normalization does not change the rotation domain. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
/-- A linearizing parameterization of any nonzero derivative. -/
structure Coordinate (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) (h : ℂ → ℂ) (R : ℝ≥0∞) : Prop where
  pos : 0 < R
  conjugacy : WithDerivative f μ (deriv h 0) h
  hol : AnalyticOnNhd ℂ h (eball 0 R)
  maps : MapsTo h (eball 0 R) U

theorem Chart.coordinate (v : Chart f μ U h R) : Coordinate f μ U h R :=
  ⟨v.pos,by rw [v.linear.first];exact withDerivative_one.mpr v.linear,v.hol,v.maps⟩

theorem Coordinate.normalize (v : Coordinate f μ U h R) :
    Chart f μ U (fun z => h (z/deriv h 0)) (scaledRadius (deriv h 0) R) := by
  have b := v.conjugacy.regular
  refine ⟨scaled_pos b v.pos,v.conjugacy.normalize,?_,fun _ u => v.maps ((div_mem b).mpr u)⟩
  intro z t
  exact (v.hol _ ((div_mem b).mpr t)).comp (f:=fun w => w/deriv h 0)
    (by fun_prop)

theorem Coordinate.same_image (v : Coordinate f μ U h R) :
    region (fun z => h (z/deriv h 0)) (scaledRadius (deriv h 0) R) = region h R :=
  image_scaled v.conjugacy.regular h R
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
