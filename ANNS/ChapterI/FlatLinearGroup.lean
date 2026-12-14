module

public import ANNS.ChapterI.FlatCocycleCurrentDuality
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # The concrete complex general linear group for the flat-bundle API

We use invertible continuous endomorphisms of C^r. Evaluation is the standard
linear action; its joint continuity is proved from continuous evaluation of
operators and the topology of the unit group. No representation hypothesis
needs to be supplied when this concrete group is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.FlatLinearGroup

abbrev LinearGroup (r : ℕ) := ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ

instance continuousAction (r : ℕ) : ContinuousSMul (LinearGroup r) (Fin r → ℂ) where
  continuous_smul := (Units.continuous_val.comp continuous_fst).clm_apply continuous_snd

theorem action_apply (r : ℕ) (g : LinearGroup r) (v : Fin r → ℂ) : g • v=g.val v := rfl

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    (c : CousinData.Cocycle ι M (LinearGroup r)) (hc : c.IsFlat)

abbrev Fiber := c.NativeFiber (F := Fin r → ℂ) hc

def adaptedCenters [SigmaCompactSpace M] :
    SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (Fiber c hc) :=
  (SmoothBundle.nonempty_adaptedCenters (E := E) (Fin r → ℂ) (Fiber c hc)).some

end ANNS.FlatLinearGroup
