module

public import ANNS.ChapterIII.HopfDiffeomorphism

/-! # ANNS III.2.129. Polar diffeomorphism and non-Kählerness for the actual complex surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter
open scoped ContDiff Manifold
attribute [local instance] dimension
local notation "𝕊" => (ModelWithCorners.prod (𝓡 3) (𝓡 1))

local notation "𝕋" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ,ℝ))

theorem polar_smooth : ContMDiff 𝕋 𝓘(ℝ,E) ∞ (show S × ℝ → domain from polar) := by
  apply (ContMDiff.subtypeVal_comp_iff domain _).mp
  have h : ContMDiff 𝕋 𝓘(ℝ,ℝ) ∞ (fun z : S × ℝ ↦ Real.exp z.2) :=
    Real.contDiff_exp.contMDiff.comp contMDiff_snd
  have hu : ContMDiff 𝕋 𝓘(ℝ,E) ∞ (fun z : S × ℝ ↦ z.1.val) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  exact h.smul hu

theorem polar_inverse_smooth : ContMDiff 𝓘(ℝ,E) 𝕋 ∞ (show domain → S × ℝ from polar.symm) := by
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x : domain ↦ (polar.symm x).2) := by
    have he : (fun x : domain ↦ (polar.symm x).2) = (fun x : domain ↦ Real.log ‖x.val‖) := by
      ext x
      obtain ⟨p,hp⟩ := polar.surjective x
      rw [← hp,Homeomorph.symm_apply_apply,polar_val,norm_smul,mem_sphere_zero_iff_norm.mp p.1.property,
        mul_one,Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp]
    rw [he]
    intro x
    apply contMDiffAt_subtype_iff (f := fun w : E ↦ Real.log ‖w‖) |>.mpr
    have hn : x.val ≠ 0 := x.property
    exact ((contDiffAt_norm ℝ hn).log (norm_ne_zero_iff.mpr hn)).contMDiffAt
  exact direction.prodMk h

def polarDiffeo : Diffeomorph 𝕋 𝓘(ℝ,E) (S × ℝ) domain ∞ where
  toEquiv := polar.toEquiv
  contMDiff_toFun := polar_smooth
  contMDiff_invFun := polar_inverse_smooth

include ha in
theorem contraction (v : S) (t : ℝ) :
    (polarDiffeo (v,t + Real.log a)).val = a • (polarDiffeo (v,t)).val := by
  change (polar (v,t + Real.log a)).val = a • (polar (v,t)).val
  rw [polar_val,polar_val,smul_smul]
  simp only [Real.exp_add,Real.exp_log ha,mul_comm]

open HolBundle.Presentation.Hodge.DeRham
theorem hopf_surface :
    IsComplexManifold (atlas ha hb).object ∧ PureDim (atlas ha hb).object 2 ∧
    CompactSpace (Space ha hb) ∧ singularBetti (Space ha hb) 1 = 1 ∧
    ∀ g : Fundamental.Metric (pure ha hb), ¬ g.Kahler := by
  obtain ⟨hm,hd,hc⟩ := surface ha hb
  exact ⟨hm,hd,hc,hopf_betti ha hb,example_2_129 ha hb⟩

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
