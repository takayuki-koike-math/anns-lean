module

public import ANNS.ChapterIII.AdjunctionNormal

/-! # ANNS III.2.145 and Exercise III.3(i). The real derivative and the underlying real tangent spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable {n m : ℕ} (a : A.Pure n) (b : B.Pure m) (F : Y → X)

abbrev realTangent (a : A.Pure n) (x : X) :=
  letI := a.charted
  TangentSpace 𝓘(ℝ,H n) x

def realDifferential (y : Y) : realTangent b y →ₗ[ℝ] realTangent a (F y) := by
  letI := a.charted
  letI := b.charted
  exact (mfderiv 𝓘(ℝ,H m) 𝓘(ℝ,H n) F y).toLinearMap

def toComplex (x : X) : realTangent a x ≃+ (TA a).V x := by
  letI := a.charted
  exact (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv.toAddEquiv.trans
    (tangentSpaceCastModel 𝓘(ℂ,H n) x).toLinearEquiv.toAddEquiv.symm

theorem toComplex_smul (x : X) (t : ℝ) (v : realTangent a x) :
    toComplex a x (t • v) = (t : ℂ) • toComplex a x v := by
  let := a.charted
  let e := tangentSpaceCastModel 𝓘(ℂ,H n) x
  let d := tangentSpaceCastModel 𝓘(ℝ,H n) x
  change e.symm (d (t • v)) = (t : ℂ) • e.symm (d v)
  rw [← e.symm.map_smul,Complex.coe_smul,d.map_smul]

theorem toComplex_derivative (hf : B.Regular A F) (y : Y) (v : realTangent b y) :
    toComplex a (F y) (realDifferential a b F y v) =
      inclusionMap a b F y (toComplex b y v) := by
  let := a.charted
  let := b.charted
  let e := tangentSpaceCastModel 𝓘(ℂ,H n) (F y)
  let d := tangentSpaceCastModel 𝓘(ℝ,H n) (F y)
  let k := tangentSpaceCastModel 𝓘(ℂ,H m) y
  let l := tangentSpaceCastModel 𝓘(ℝ,H m) y
  change e.symm (d (mfderiv 𝓘(ℝ,H m) 𝓘(ℝ,H n) F y v)) =
    mfderiv 𝓘(ℂ,H m) 𝓘(ℂ,H n) F y (k.symm (l v))
  apply e.injective
  rw [e.apply_symm_apply]
  exact (b.mfderiv_real a hf y v).trans
    ((congrArg (b.derivative a F y) (k.apply_symm_apply (l v)).symm).trans
      (b.mfderiv_complex a hf y _).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction