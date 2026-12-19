module

public import ANNS.ChapterIII.RegularizingFamily
public import ANNS.ChapterIII.PassCompleteBound

/-! # ANNS III.2.113. Uniform estimates on tails of the regularizing sequence -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {s : P.SingularMetric} {ε : X → ℝ} {a : ℕ → P.Metric} {δ : ℕ → X → ℝ}
    {u : L2Forms g (a 0) n (q+1)} {v : ∀ i,L2Forms g (a i) n (q+1)}
    (ha : Regularizes g s ε a δ) (hε : ∀ x,0 < ε x)
    (hu : u ∈ (dolbeault g (a 0) n (q+1)).ker)
    (hm : Integrable (singularMass g (a 0) s u) (dV g))
    (hi : Integrable (fun x ↦ singularMass g (a 0) s u x / degreeFactor (q+1) ε x) (dV g))

def regularizedEstimate
    (hv : ∀ i,lowerL2 g (ha.increases.mono (Nat.zero_le i)) n (q+1) (v i) = u)
    (G : Fundamental.Metric b) (he : Dominates G g) (j : ℕ) :
    CommonEstimate G (a j) (changeL2 g (a j) G he (q+1) (v j)) (fun i ↦ a (j+i))
      (fun x ↦ singularMass g (a 0) s u x / degreeFactor (q+1) ε x / ratio g G x)
      (fun x ↦ singularMass g (a 0) s u x / ratio g G x)
      (fun i ↦ degreeFactor (q+1) (δ (j+i))) where
  mono := fun {_ _} h ↦ ha.increases.mono (Nat.add_le_add_left h j)
  below := fun i ↦ ha.increases.mono (Nat.le_add_right j i)
  terms := fun i ↦ changeL2 g (a (j+i)) G he (q+1) (v (j+i))
  lower := by
    intro i
    rw [change_lowerL2]
    apply congrArg (changeL2 g (a j) G he (q+1))
    apply lowerL2_injective g (ha.increases.mono (Nat.zero_le j))
    rw [lowerL2_trans,hv,hv]
  closed := change_closed g (a j) G he ((lowerL2_closed g
    (ha.increases.mono (Nat.zero_le j)) _).mp (by rw [hv];exact hu))
  charge := fun i ↦ cost_with_majorant g (a (j+i)) G he hε (ha.loss.continuous _)
    (ha.loss.nonneg _) (ha.lower _) hm (singularMass_nonnegative g (a 0) s u)
    hi (mass_bound g ha.increases (hv (j+i)))
  errors := error_shift g G ha.loss j (q+1)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
