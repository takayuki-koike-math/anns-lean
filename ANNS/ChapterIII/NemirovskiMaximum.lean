module

public import ANNS.ChapterIII.NemirovskiSecondTest
public import ANNS.ChapterIII.NemirovskiDeterminant

/-! # ANNS III.2.191. A local maximum of a strictly plurisubharmonic function minus a function of the level forces nonzero tangential curvature. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
open ComplexTangent Hypersurface Defining OneOne Wirtinger Levi Jet
open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Chain
open Filter Set Function
open scoped Real Topology ContDiff ComplexOrder ComplexConjugate Matrix
variable {f g : H 2 → ℝ} {x y : H 2} {M U : Set (H 2)} {q : ℝ → ℝ} {s t : ℝ}

theorem quad_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : H 2) :
    quad (fun y => g y - f y) x v = quad g x v - quad f x v := by
  simp only [quad_real,sndD_sub hg hf]
  ring

theorem tangential_comp (hf : ContDiffAt ℝ 2 f x) (hq : ContDiffAt ℝ 2 q (f x)) :
    quad (q ∘ f) x (tangentVector f x) = deriv q (f x) * tangential f x := by
  obtain ⟨a,b⟩ := (formula_102 (hf.differentiableAt (by norm_num)) _).mp (tangent_mem f x)
  rw [quad_comp hq hf,first_scalar]
  simp only [outer,a,b,map_zero,add_zero,zero_div,tangential]

theorem positive_at_contact (hf : ContDiffAt ℝ 2 f x) (h : fderiv ℝ f x ≠ 0)
    (hp : (matrix f x).PosSemidef) (hg : ContDiffAt ℝ 2 g x)
    (hs : StrictAt (Plane.ofReal g) x) (hq : ContDiffAt ℝ 2 q (f x))
    (m : IsLocalMax (fun y => g y - q (f y)) x) :
    0 < tangential f x := by
  have p := (strict_at hg).mp hs _ (tangent_ne (hf.differentiableAt (by simp)) h)
  have e := quad_max (hg.sub (hq.comp x hf)) m (tangentVector f x)
  rw [quad_sub (hq.comp x hf) hg,tangential_comp hf hq,sub_nonpos] at e
  exact (tangential_nonneg hf hp).lt_of_ne fun z => by
    rw [← z,mul_zero] at e
    exact (not_lt_of_ge e) p

end ANNS.ChapterIII.Nemirovski

