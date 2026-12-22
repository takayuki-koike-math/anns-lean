module

public import ANNS.ChapterIII.TestIntegrationByParts
public import ANNS.ChapterIII.RestrictionCurrent
public import ANNS.ChapterIII.LocalLogPotential

/-! # ANNS III.2.100. Smooth Hessians in test variables and the III.2.81 criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open Bidegree.WithFrame Bidegree.WithFrame.Connection Hypersurface

variable {x : H n}

def smoothScalar (hg : ContDiffOn ℝ ∞ g Ω) : Scalar Ω :=
  ofSmooth (lift g) (Complex.ofRealCLM.contDiff.comp_contDiffOn hg)

theorem smoothScalar_eq (hg : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω) :
    (smoothScalar hg).val =ᶠ[𝓝 x] lift g := ofSmooth_eq _ _ hx

def smoothForm (hg : ContDiffOn ℝ ∞ g Ω) : Local Ω :=
  Complex.I • onForms Ω .hol (onForms Ω .anti (scalar Ω (smoothScalar hg)))

theorem smoothForm_eval (hg : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω) :
    Bidegree.evaluate Ω x (smoothForm hg) = ppForm OneOne.singleRow (Levi.hessian (lift g) x) := by
  rw [smoothForm,scalar_eq,iddbar_form _ hx,FubiniStudy.hessian_congr (smoothScalar_eq hg hx)]

theorem smoothForm_positive (hg : ContDiffOn ℝ ∞ g Ω) (hp : Psh Ω (Plane.ofReal g))
    (hx : x ∈ Ω) : StrongAt 1 (Bidegree.evaluate Ω x (smoothForm hg)) := by
  rw [smoothForm_eval hg hx]
  exact strong_of_psd ((proposition_2_81 Ω.isOpen (hg.of_le (by simp))).mp hp x hx)

theorem smoothForm_zero (hg : ContDiffOn ℝ ∞ g Ω) (hh : Pluriharmonic.On Ω (lift g)) :
    smoothForm hg = 0 := by
  apply evaluate_ext
  intro y hy
  rw [smoothForm_eval hg hy,(Pluriharmonic.at_iff.mp (hh _ hy)).2,map_zero]
  simp [ppForm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
