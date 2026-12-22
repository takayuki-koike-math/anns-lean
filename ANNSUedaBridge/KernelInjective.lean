module

public import ANNSUedaBridge.KernelFrames

/-! # ANNS IV.6.11. Logarithms at 1 detect the kernel of exponentiation. -/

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

open Line.GlobalJet

variable (c : Cycle (power C n) T) (b : ∀ i,(along C).group (T i))
    (hb : ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
      (b i).val ⟨p,hi⟩ = (exponent c).val i j p hi hj + (b j).val ⟨p,hj⟩)

theorem cancel_exponent (hr : Rigid C) (h : (exponent c).cohomology = 0) :
    (toRegular c).cohomology = 0 := by
  obtain ⟨d,hd⟩ := (exponent c).zero_iff_glues.mp h
  obtain ⟨w,hw,e⟩ := based_frames c d hd hr
  let l (i : I) : (convergent C).group (T i) :=
    ⟨_,regular_logarithm (w i).property (hw i)⟩
  refine (toRegular c).zero_iff_glues.mpr ⟨l,?_⟩
  intro i j p hi hj
  change logarithm _ (hw i ⟨p,hi⟩) = c.val i j p hi hj + logarithm _ (hw j ⟨p,hj⟩)
  apply injective_zero (logarithm_eval _ _)
  · rw [map_add,eval_zero (power_at c i j p hi hj),logarithm_eval,add_zero]
  · rw [map_add,exponential_logarithm,exponential_logarithm]
    exact e i j p hi hj

theorem cancel_kernel (hr : Rigid C) (x : (convergent C).HOne)
    (h : restriction C n x = 0) (hx : expH C x = 0) : x = 0 := by
  obtain ⟨ξ,rfl⟩ := (restriction_zero x).mp h
  obtain ⟨J,D,d,rfl⟩ := Cycle.represents (P := power C n) ξ
  exact (include_class d).trans (cancel_exponent d hr ((exponent_class d).symm.trans hx))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
