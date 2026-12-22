module

public import ANNSUedaBridge.FormalGermRing

/-! # ANNS IV.6.15, arbitrary dimension. Exponentiation reflects any prescribed order at a zero -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

theorem good_exp (hf : L.Good f x) : L.Good (Complex.exp ∘ f) x :=
  hf.postcomp analyticAt_cexp

theorem good_log (hf : L.Good f x) (h : f x ∈ Complex.slitPlane) :
    L.Good (Complex.log ∘ f) x :=
  hf.postcomp (analyticAt_clog h)

theorem good_log_one (hf : L.Good f x) (h : f x = 1) :
    L.Good (Complex.log ∘ f) x :=
  good_log hf (by rw [h]; exact Complex.one_mem_slitPlane)

/-- This uses divisibility by a unit in the stalk, with no assertion that the
ideal is principal. The input J can in particular be an arbitrary ideal power. -/
theorem exp_congruence (hf : L.Good f x) (h : f x = 0) (J : Ideal (Ring L x)) :
    germ L x (Complex.exp ∘ f) - 1 ∈ J ↔ germ L x f ∈ J := by
  let g := dslope Complex.exp 0 ∘ f
  have hg : L.Good g x := hf.postcomp (analyticAt_cexp.dslope _)
  have hi : IsUnit (germ L x g) := germ_unit hg (by
    simp [g,h,dslope_same,Complex.deriv_exp])
  have k : (Complex.exp ∘ f) - 1 = f * g := by
    funext y
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply,g,Function.comp_apply,sub_zero,
      smul_eq_mul,Complex.exp_zero] using (sub_smul_dslope Complex.exp 0 (f y)).symm
  rw [← germ_one (x:=x) (L:=L),← germ_sub (good_exp hf) (g:=1) analyticAt_const,
    k,germ_mul hf hg]
  obtain ⟨u,hu⟩ := hi
  rw [← hu]
  constructor
  · intro k
    simpa only [mul_assoc,Units.mul_inv, mul_one] using J.mul_mem_right (↑u⁻¹) k
  exact J.mul_mem_right _

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
