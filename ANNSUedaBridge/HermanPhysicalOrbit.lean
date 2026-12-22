module

public import ANNSUedaBridge.HermanPhysicalTurn

/-! # ANNS III.3.11. All chart laws needed for the transport of complex periodic orbits. -/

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
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.orbit_chart (a : PeriodData A d r F J) :
    OrbitChart A F (quotientLift A d F J) (physicalAngle A d J) where
  long := a.long
  drift _ _ h := a.physical_drift h
  height _ i h := a.physical_height ⟨by linarith [i.1],i.2⟩ h
  flat _ i j h := a.physical_flat (by linarith) j h
  seam _ i h u j := a.physical_seam i h u j
  turn _ i h u j := a.physical_turn i h u j
end Herman
end
end ANNS.ChapterIII.Dynamics
