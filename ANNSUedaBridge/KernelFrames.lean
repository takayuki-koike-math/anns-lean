module

public import ANNSUedaBridge.KernelReduced

/-! # ANNS IV.6.11. Removing the common global factor from analytic frames. -/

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

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem based_sub {x : X} (b u : AnalyticGerm.Star x)
    (h : AnalyticGerm.eval x u.toMul.val = AnalyticGerm.eval x b.toMul.val) :
    Based (b - u) := by
  apply mul_right_cancel₀ (eval_ne x u)
  rw [one_mul,← map_mul,h]
  exact congrArg (fun a : AnalyticGerm.Star x => AnalyticGerm.eval x a.toMul.val)
    (sub_add_cancel b u)

include hb in
theorem based_frames (hr : Rigid C) :
    ∃ w : ∀ i,(along C).group (T i), (∀ i (q : T i),Based ((w i).val q)) ∧
      ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
        (w i).val ⟨p,hi⟩ = (exponent c).val i j p hi hj + (w j).val ⟨p,hj⟩ := by
  obtain ⟨u,hu⟩ := reduce_value c b hb hr
  let w (i : I) := b i - (along C).resHom (homOfLE (le_top : T i ≤ ⊤)) u
  refine ⟨w,fun i q => based_sub _ _ (hu i q.val q.property),?_⟩
  intro i j p hi hj
  change (b i).val ⟨p,hi⟩ - u.val ⟨p,trivial⟩ =
    (exponent c).val i j p hi hj + ((b j).val ⟨p,hj⟩ - u.val ⟨p,trivial⟩)
  rw [hb i j p hi hj,add_sub_assoc]

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
