module

public import ANNS.ChapterIII.SmoothComparison
public import ANNS.ChapterIII.SmoothComplexStructure
public import ANNS.ChapterIII.TangentIdentification

/-! # ANNS III.2, (139). Holomorphic differential, real differential and complexification -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open Complexification Complex
open scoped TensorProduct

def derivative (h : A.Pure n) (k : B.Pure m) (F : X → Y) (x : X) : H n →L[ℂ] H m :=
  fderiv ℂ (k.coord (F x) ∘ F ∘ (h.coord x).symm) (h.coord x x)

theorem mfderiv_complex (hF : A.Regular B F) (x : X) :
    letI := h.charted
    letI := k.charted
    ∀ v : TangentSpace 𝓘(ℂ,H n) x,
      tangentSpaceCastModel 𝓘(ℂ,H m) (F x) (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H m) F x v) =
        h.derivative k F x (tangentSpaceCastModel 𝓘(ℂ,H n) x v) := by
  let := h.charted
  let := k.charted
  intro v
  rw [mfderiv,ite_eq_left ((h.mdifferentiable_iff k).mp hF x),modelWithCornersSelf_coe,range_id,
    fderivWithin_univ]
  rfl

theorem mfderiv_real (hF : A.Regular B F) (x : X) :
    letI := h.charted
    letI := k.charted
    ∀ v : TangentSpace 𝓘(ℝ,H n) x,
      tangentSpaceCastModel 𝓘(ℝ,H m) (F x) (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H m) F x v) =
        h.derivative k F x (tangentSpaceCastModel 𝓘(ℝ,H n) x v) := by
  let := h.charted
  let := k.charted
  intro v
  have hf := (h.smooth k hF 1 x).mdifferentiableAt one_ne_zero
  rw [mfderiv,ite_eq_left hf,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  have ht := ((h.chart_iff k).mp (hF x)).2.differentiableAt
  exact DFunLike.congr_fun (ht.hasFDerivAt.restrictScalars ℝ).fderiv _

def tangent10 (h : A.Pure n) (p : X) :
    letI := h.charted
    TangentSpace 𝓘(ℂ,H n) p ≃ₗ[ℂ] Module.End.eigenspace ((h.complexStructure p).baseChange ℂ) I :=
  letI := h.charted
  (tangentSpaceCastModel 𝓘(ℂ,H n) p).toLinearEquiv.trans
    (identification (tangentSpaceCastModel 𝓘(ℝ,H n) p).toLinearEquiv)

theorem tangent10_natural (hF : A.Regular B F) (x : X) :
    letI := h.charted
    letI := k.charted
    ∀ v : TangentSpace 𝓘(ℂ,H n) x,
      (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H m) F x).toLinearMap.baseChange ℂ (h.tangent10 x v).val =
        (k.tangent10 (F x) (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H m) F x v)).val := by
  let := h.charted
  let := k.charted
  intro v
  let e := (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv
  let d := (tangentSpaceCastModel 𝓘(ℝ,H m) (F x)).toLinearEquiv
  let u := tangentSpaceCastModel 𝓘(ℂ,H n) x v
  have ht := natural e d (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H m) F x).toLinearMap
    (h.derivative k F x).toLinearMap (h.mfderiv_real k hF x) (e.symm u)
  rw [e.apply_symm_apply] at ht
  exact ht.trans (congrArg (fun a ↦ (identification d a).val) (h.mfderiv_complex k hF x v).symm)

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
