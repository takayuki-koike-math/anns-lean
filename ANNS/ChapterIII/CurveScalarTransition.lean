module

public import ANNS.ChapterIII.CurveScalarChart

/-! # ANNS III.2.178. The scalar derivative of a transition map and the canonical cocycle -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


def jac (b : A.Pure 1) (i j x : X) : ℂ :=
  (Jacobian.hol ((b.coord i).symm.trans (b.coord j)) (b.coord i x)).det

theorem derivative (hi : x ∈ (chart b i).source) (hj : x ∈ (chart b j).source) :
    HasDerivAt ((chart b j) ∘ (chart b i).symm) (jac b i j x) (chart b i x) := by
  let u := b.coord i x
  let F := (b.coord i).symm.trans (b.coord j)
  have ha : AnalyticAt ℂ F (plane.symm (plane u)) := by
    rw [plane.symm_apply_apply]
    exact b.analytic ⟨hi.1,hj.1⟩
  have hd := (plane.toContinuousLinearMap.hasFDerivAt.comp (plane u)
    (ha.differentiableAt.hasFDerivAt.comp (plane u)
      plane.symm.toContinuousLinearMap.hasFDerivAt)).hasDerivAt
  change HasDerivAt ((chart b j) ∘ (chart b i).symm) (plane (fderiv ℂ F (plane.symm (plane u)) (plane.symm 1))) _ at hd
  rw [plane.symm_apply_apply,← Jacobian.hol_mulVec] at hd
  convert hd using 1
  change (Jacobian.hol F u).det = ((Jacobian.hol F u).mulVec (plane.symm 1)) 0
  simp [Matrix.mulVec,dotProduct,Hypersurface.plane_symm]
  rfl

def Represents (e : (Tangent.canonical b).data.Frame ⊤) (f : X → ℂ) (x : X) : Prop :=
  ∀ i,x ∈ (chart b i).source →
    HasDerivAt (f ∘ (chart b i).symm) (coeff e i x) (chart b i x)

theorem represents_of (hi : x ∈ (chart b i).source)
    (h : HasDerivAt (f ∘ (chart b i).symm) (coeff e i x) (chart b i x)) :
    Represents e f x := by
  intro j hj
  have hc : (chart b i ∘ (chart b j).symm) (chart b j x) = chart b i x := by
    rw [Function.comp_apply,(chart b j).left_inv hj]
  rw [← hc] at h
  have hd := h.comp (chart b j x) (derivative hj hi)
  rw [mul_comm,show jac b j i x * coeff e i x = coeff e j x from
    (coeff_change e j i hj.1 hi.1).symm] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [((chart b j).tendsto_symm hj).eventually
    ((chart b i).eventually_left_inverse hi)] with z hz
  exact congrArg f hz.symm

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
