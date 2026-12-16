module

public import ANNS.ChapterII.RingedFunctions
public import ANNS.ChapterII.SmoothModulesFine
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # II.3.90 and II.3.97. Continuous, smooth and holomorphic examples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open scoped ContDiff Manifold
namespace Functions

def continuous (X : TopCat.{0}) : Functions X where
  toFunctionRegularity := FunctionRegularity.continuousFunctions X
  const _ _ := continuousAt_const
  cont h := h
  inv h hn := ContinuousAt.inv₀ h hn

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : TopCat.{0}) [ChartedSpace H X]

def smooth : Functions X where
  toFunctionRegularity := FunctionRegularity.smoothFunctions I X
  const _ _ := contMDiffAt_const
  cont h := ContMDiffAt.continuousAt h
  inv {_ x} h hn := (contDiffAt_inv ℝ hn).contMDiffAt.comp x h

/-- Complex differentiability on a neighborhood, with the induced charts on Ω. -/
def holomorphic (Ω : Opens ℂ) : Functions (TopCat.of Ω) where
  good f x := MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  zero _ := mdifferentiableAt_const
  one _ := mdifferentiableAt_const
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg
  const _ _ := mdifferentiableAt_const
  cont h := h.continuousAt
  inv {_ x} h hn := (differentiableAt_inv hn).mdifferentiableAt.comp x h

def example_3_90_continuous (T : TopCat.{0}) : LocRingSpC := (continuous T).object

def example_3_90_holomorphic (Ω : Opens ℂ) : LocRingSpC := (holomorphic Ω).object

def example_3_97 : LocRingSpC := (smooth I X).object

end Functions
end ANNS.ChapterII.Ringed
