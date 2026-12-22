module

public import ANNS.ChapterIII.ProjectivePuncture

/-! # ANNS III.2.128. The overlap is the punctured affine space and retracts to the odd sphere -/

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

def overlap (n : ℕ) : ↥(puncture n ∩ affine n) ≃ₜ ↥(({0} : Set (H n))ᶜ) where
  toFun p := ⟨chart n ⟨p.val,p.property.2⟩,by
    have e := chart_inverse (chart n ⟨p.val,p.property.2⟩)
    rw [Homeomorph.symm_apply_apply] at e
    have h : p.val ∈ puncture n := p.property.1
    change p.val = _ at e
    rw [e,mem_puncture] at h
    exact h⟩
  invFun z := ⟨((chart n).symm z.val).val, by
    refine ⟨?_,((chart n).symm z.val).property⟩
    rw [chart_inverse,mem_puncture]
    exact z.property⟩
  left_inv p := Subtype.ext (congrArg (fun y : affine n ↦ y.val)
    ((chart n).symm_apply_apply ⟨p.val,p.property.2⟩))
  right_inv z := Subtype.ext ((chart n).apply_symm_apply z.val)
  continuous_toFun := ((chart n).continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp
    ((chart n).symm.continuous.comp continuous_subtypeVal)).subtype_mk _

def overlapSphere (n : ℕ) : ↥(puncture (n+1) ∩ affine (n+1)) ≃ₕ ANNS.Spheres.Round (2*n+1) := by
  let E := H (n+1)
  let F := ANNS.Spheres.Eucl (2*n+1+1)
  have e : Module.finrank ℝ E = Module.finrank ℝ F := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex,
      show Module.finrank ℂ E = n+1 by simp [E,H],show Module.finrank ℝ F = 2*n+1+1 by
        simp [F,ANNS.Spheres.Eucl]]
    omega
  let a : E ≃ₜ F := (ContinuousLinearEquiv.ofFinrankEq e).toHomeomorph
  exact ((overlap (n+1)).trans (ANNS.Spheres.puncturedHomeomorph a)).toHomotopyEquiv.trans
    (ANNS.Spheres.puncturedHomotopyEquiv F)

end ANNS.ChapterIII.ProjectiveTopology
