module

public import ANNS.ChapterIII.TopDensityPolarization
public import ANNS.ChapterIII.SingularChangeReference

/-! # ANNS III.2.112. Weighted pairings over measurable sets in top holomorphic degree -/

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

set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)


/-- Section values are read in the fibre of any smooth metric h. -/
def bundleWeight (s : P.SingularMetric) (x : X) : ℝ :=
  Real.exp (-(s.rebase h).correction x)

theorem bundleWeight_pos (s : P.SingularMetric) (x : X) : 0 < bundleWeight h s x :=
  Real.exp_pos _

theorem bundleWeight_pair (s : P.SingularMetric) (x : X) (v w : V x) :
    (bundleWeight h s x : ℂ) * h.form x v w = s.form x v w :=
  s.rebase_form h x v w

theorem bundleWeight_smooth (k : P.Metric) (x : X) :
    bundleWeight h (SingularMetric.ofSmooth k) x = h.ratio k x := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  have he := (SingularMetric.ofSmooth k).rebase_weight a h ha
  rw [SingularMetric.smooth_weight] at he
  change (SingularMetric.ofSmooth k |>.rebase h).correction x + h.weight a x = k.weight a x at he
  rw [bundleWeight,eq_sub_of_add_eq he,← h.psi_apply k a ha,h.exp_psi]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def weightedPair (s : P.SingularMetric) (S : Set X) (v w : ∀ x,Fibre g h n q x) : ℂ :=
  ∫ x in S, (bundleWeight h s x : ℂ) * ⟪w x,v x⟫_ℂ ∂dV g

def weightedSquare (s : P.SingularMetric) (S : Set X) (v : ∀ x,Fibre g h n q x) : ℝ :=
  ∫ x in S, bundleWeight h s x * ‖v x‖ ^ 2 ∂dV g

theorem weighted_top_pair (s : P.SingularMetric) {S : Set X} (hs : MeasurableSet S)
    (v w : ∀ x,Fibre g h n 0 x) :
    weightedPair g' h s S (fun x ↦ changeFibre g h g' n 0 x (v x))
      (fun x ↦ changeFibre g h g' n 0 x (w x)) = weightedPair g h s S v w := by
  rw [weightedPair,weightedPair,setIntegral_change g g' hs]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Complex.real_smul,mul_left_comm,top_pair])

theorem weighted_top_square (s : P.SingularMetric) {S : Set X} (hs : MeasurableSet S)
    (v : ∀ x,Fibre g h n 0 x) :
    weightedSquare g' h s S (fun x ↦ changeFibre g h g' n 0 x (v x)) =
      weightedSquare g h s S v := by
  rw [weightedSquare,weightedSquare,setIntegral_change g g' hs]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [smul_eq_mul,mul_left_comm,formula_185_eq])

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
