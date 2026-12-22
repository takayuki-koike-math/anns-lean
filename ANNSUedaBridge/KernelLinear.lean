module

public import ANNSUedaBridge.CohomologyLinear
public import ANNSUedaBridge.KernelCurve

/-! # ANNS IV.6.13. The restriction maps are complex linear. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard


def holAction (C : Set X) :
    Coeff.Scalar (E := fun p : C => Stalk p.val) (convergent C) where
  value p := AnalyticGerm.constant p.val
  regular z {_} {f} hf := Regular.mul (regular_const z) (show Regular Subtype.val f from hf)

def jetAction (C : Set X) (n : ℕ) :
    Coeff.Scalar (E := fun p : C => R p n) (jets C n) where
  value p := (FormalCoefficient.quotient p n).comp (AnalyticGerm.constant p.val)
  regular z {V} {_} hf := by
    let k : S V n := representativeSection (Conormal.ScalarRepresentative.const C V z) _
    exact local_mul C _ k.property hf

scoped instance holModule (C : Set X) : Module ℂ (convergent C).HOne := (holAction C).module

scoped instance jetModule (C : Set X) (n : ℕ) : Module ℂ (jets C n).HOne := (jetAction C n).module

theorem respects_scalars (n : ℕ) (z : ℂ) (x : (convergent C).HOne) :
    restriction C n (z • x) = z • restriction C n x :=
  Coeff.Scalar.natural (holAction C) (jetAction C n) (projection n) (projects n)
    (fun p _ _ => map_mul (FormalCoefficient.quotient p n) _ _) z x

def linearRestriction (C : Set X) (n : ℕ) : (convergent C).HOne →ₗ[ℂ] (jets C n).HOne where
  toFun := restriction C n
  map_add' := map_add _
  map_smul' := respects_scalars n

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
