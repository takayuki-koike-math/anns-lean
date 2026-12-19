module

public import ANNS.ChapterIII.LocalQuadraticDensity
public import ANNS.ChapterIII.CanonicalWeightFormula

/-! # ANNS III.2.(182). The local density formula for (n,0)-currents with locally L² coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

def gramOn (a : P.Display) (z : H a.dim) : OneOne.Mat r :=
  Matrix.of fun i j ↦ (h.M a i j).val z

theorem gramOn_eq (a : P.Display) (z : a.domain) :
    gramOn h a z = evalM z r (h.M a) := rfl

theorem gramOn_continuous (a : P.Display) (i j : Fin r) :
    ContinuousOn (fun z ↦ gramOn h a z i j) a.domain := (h.M a i j).property.1.continuousOn

theorem gramOn_pos (a : P.Display) (z : H a.dim) (hz : z ∈ a.domain) :
    (gramOn h a z).PosDef := h.eval_posDef a ⟨z,hz⟩

/-- In each chart the coefficient of the oriented top form is locally
integrable. The scalar on the right is independent of the base metric. -/
theorem formula_182_current (a : P.Display) {u : H a.dim → H r} (hu : LocalSquare a.domain u) :
    let D := coordinateDensity (a.baseMetric g).m (gramOn h a) u u
    LocallyIntegrableOn D a.domain ∧
    ∀ z ∈ a.domain, D z = star (u z) ⬝ᵥ gramOn h a z *ᵥ u z ∧ 0 ≤ D z := by
  intro D
  refine ⟨local_density hu hu (gramOn_continuous h a) (a.baseMetric g).pos,fun z hz ↦ ?_⟩
  have he := canonical_matrix ((a.baseMetric g).pos z hz) (gramOn h a z) (u z) (u z)
  refine ⟨he,?_⟩
  rw [show D z = _ from he]
  exact (gramOn_pos h a z hz).posSemidef.dotProduct_mulVec_nonneg (u z)

theorem density_182 {v : P.MixedForm U} (hv : P.ofDegree n 0 v.val)
    (a : P.Inside U) (z : a.val.domain) :
    ((a.val.baseMetric g).m z).det * pointPair g h v v a z =
      Complex.I ^ (n*n) * density a.val.dim
        (Bidegree.evaluate a.val.domain z ((h.pair v v).val a)) := by
  have he := congrArg (density a.val.dim) (formula_182 g h hv a z)
  rw [map_smul,map_smul,density_volume,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm (pointPair _ _ _ _ _ _)] at he
  exact he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
