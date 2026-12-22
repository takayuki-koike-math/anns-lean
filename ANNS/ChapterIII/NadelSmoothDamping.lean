module

public import ANNS.ChapterIII.NadelTwist
public import ANNS.ChapterIII.LineRescaling

/-! # ANNS III.2.135. Smooth rescaling and invariance of ratios along an approximating sequence -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable {v : X → ℝ} (a : Damping A v)

def dampMetric : P.Metric where
  form := (twist a (SingularMetric.ofSmooth h)).form
  symm := (twist a (SingularMetric.ofSmooth h)).symm
  pos := (twist a (SingularMetric.ofSmooth h)).pos
  smooth d i j := by
    have hv := (Complex.ofRealCLM.contDiff.comp_contDiffOn (a.local_smooth d).neg.exp).mul
      (h.smooth d i j)
    refine hv.congr (fun z _ => ?_)
    simp only [SingularMetric.pair,twist,SingularMetric.ofSmooth,zero_add,Function.comp_apply]
    rfl

theorem damp_pair (x : X) (u w : V x) :
    (dampMetric h a).form x u w = (Real.exp (-v x) : ℂ) * h.form x u w := by
  simp [dampMetric,SingularMetric.pair,twist,SingularMetric.ofSmooth]

theorem damp_psi : h.ψ (dampMetric h a) = v :=
  (h.psi_unique _ v (damp_pair h a)).symm

theorem ratio_damp (x : X) : h.ratio (dampMetric h a) x = Real.exp (-v x) := by
  rw [← h.exp_psi,damp_psi]

theorem damp_ratio (x : X) :
    (dampMetric h a).ratio (dampMetric k a) x = h.ratio k x := by
  apply mul_left_cancel₀ (h.ratio_pos (dampMetric h a) x).ne'
  rw [ratio_mul,← ratio_mul h k (dampMetric k a),ratio_damp,ratio_damp,mul_comm]

theorem damp_weight (d : P.Display) :
    EqOn ((dampMetric h a).weight d) (h.weight d + v) d.base := by
  intro x hx
  have he := h.psi_apply (dampMetric h a) d hx
  rw [damp_psi] at he
  rw [Pi.add_apply]
  linarith

theorem damp_limit (s : P.SingularMetric) (x : X) :
    bundleWeight (dampMetric h a) (twist a s) x = bundleWeight h s x := by
  apply mul_right_cancel₀ (h.ratio_pos (dampMetric h a) x).ne'
  rw [bundleWeight_change h (dampMetric h a),ratio_damp,mul_comm _ (Real.exp _)]
  simp only [bundleWeight,SingularMetric.rebase,twist,Pi.sub_apply,Pi.add_apply]
  rw [← Real.exp_add]
  congr 1
  ring

end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
