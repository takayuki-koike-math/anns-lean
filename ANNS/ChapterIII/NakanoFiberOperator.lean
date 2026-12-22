module

public import ANNS.ChapterIII.NakanoIdentity

/-! # ANNS III.2.106. Evaluating the curvature commutator as a pointwise endomorphism, with no derivatives of the argument -/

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

open NormalCoordinates

/-- Coefficients of the actual Chern form in a display. -/
def thetaValue (h : P.Metric) (a : P.Inside U) (z : a.val.domain) :
    Matrix (Fin r) (Fin r) (Alg a.val.dim) :=
  Matrix.of fun i j ↦ Bidegree.evaluate a.val.domain z ((h.Θ U).val a i j)

def actMatrix (M : Matrix (Fin r) (Fin r) (Alg n)) : Module.End ℂ (Coeff n r) where
  toFun v := M *ᵥ v
  map_add' v w := Matrix.mulVec_add M v w
  map_smul' c v := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,mul_smul_comm,Finset.smul_sum,
      RingHom.id_apply]

def lowerColumn (A : Mat n) (r : ℕ) : Module.End ℂ (Coeff n r) :=
  LinearMap.pi fun i ↦ (lower A).comp (LinearMap.proj i)

/-- Pointwise operator [iΘ,Λ] on the full exterior algebra with bundle coefficients. -/
def fiberA (A : Mat n) (M : Matrix (Fin r) (Fin r) (Alg n)) :
    Module.End ℂ (Coeff n r) :=
  Complex.I • ((actMatrix M).comp (lowerColumn A r) - (lowerColumn A r).comp (actMatrix M))

theorem theta_value (u : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    values ((h.Θ U).wedge u) a z = actMatrix (thetaValue h a z) (values u a z) := by
  funext i
  change Bidegree.evaluate a.val.domain z (∑ j,(h.Θ U).val a i j * u.val a j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ wedge_eval _ _ _

set_option maxRecDepth 4096

theorem lower_values (u : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    values (lowerE g P U u) a z =
      lowerColumn ((a.val.baseMetric g).m z) r (values u a z) :=
  symbol_values g Natural.down u a z

theorem nakano_values (u : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    values (nakano g h U u) a z =
      fiberA ((a.val.baseMetric g).m z) (thetaValue h a z) (values u a z) := by
  have hv (v w : P.MixedForm U) : values (Complex.I • (v-w)) a z =
      Complex.I • (values v a z - values w a z) := by
    funext i
    change Bidegree.evaluate a.val.domain z (Complex.I • (v.val a i - w.val a i)) = _
    rw [map_smul,map_sub]
    rfl
  rw [nakano_action,hv,theta_value,lower_values,lower_values,theta_value]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
