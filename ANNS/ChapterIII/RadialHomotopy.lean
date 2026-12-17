module

public import ANNS.ChapterIII.RadialAverageForms
public import ANNS.ChapterIII.RadialFundamental

/-! # ANNS III.2.22. The cochain homotopy on every star-convex chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory
variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

def homotopy (k : ℕ) : Module.End ℂ (Local U) :=
  (insert (coords U b)).comp (average h k)

theorem homotopy_total {v : Local U} (hv : v ∈ totalDegree U (k+1)) :
    homotopy h k v ∈ totalDegree U k :=
  insert_total _ (average_total h k hv)

theorem fundamental_forms (k : ℕ) (v : Local U) :
    TensorProduct.map (fieldDerivative (coords U b)) LinearMap.id (average h k v) +
      (↑(k+1) : ℂ) • average h k v = v := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    rw [average_pure,TensorProduct.map_tmul,LinearMap.id_apply,← tmul_smul,← smul_tmul,
      ← add_tmul,fundamental h]
  | add _ _ h₁ h₂ =>
    rw [map_add,map_add,smul_add,add_add_add_comm,h₁,h₂]

theorem formula {v : Local U} (hv : v ∈ totalDegree U (k+1)) :
    d (direction U) (homotopy h k v) + homotopy h (k+1) (d (direction U) v) = v := by
  rw [homotopy,homotopy,LinearMap.comp_apply,LinearMap.comp_apply,← average_d,
    cartan (coords_radial b) (average_total h k hv),fundamental_forms]

theorem primitive {v : Local U} (hv : v ∈ totalDegree U (k+1))
    (hd : d (direction U) v = 0) : d (direction U) (homotopy h k v) = v := by
  have g := formula h hv
  rwa [hd,map_zero,add_zero] at g

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
