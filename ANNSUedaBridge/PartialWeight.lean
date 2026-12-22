module

public import ANNSUedaBridge.DilationWeight
public import ANNSUedaBridge.PanelKernel
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # ANNS IV.3.3. Holomorphic dependence on the point of the surface. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped ContDiff Manifold
namespace Homogeneous
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {z : ℂ × X} {F : ℂ × X → ℂ}

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ))

/-- A partial derivative in the scalar variable is jointly holomorphic. -/
theorem first (h : ContMDiffAt J 𝓘(ℂ) ∞ F z) :
    ContMDiffAt J 𝓘(ℂ) ∞ (fun p : ℂ × X => deriv (fun t => F (t,p.2)) p.1) z := by
  let f : (ℂ × X) → ℂ → ℂ := fun p t => F (t,p.2)
  have h1 : ContMDiffAt (ModelWithCorners.prod J 𝓘(ℂ)) 𝓘(ℂ) ∞ (uncurry f) (z,z.1) :=
    h.comp (z,z.1) (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have h2 : ContMDiffAt J 𝓘(ℂ) ∞ Prod.fst z := contMDiffAt_fst
  have h3 := ContMDiffAt.mfderiv f Prod.fst h1 h2 (by simp)
  rw [inTangentCoordinates_model_space] at h3
  have h4 := h3.clm_apply (contMDiffAt_const (c := (1:ℂ)))
  simp only [mfderiv_eq_fderiv] at h4
  exact h4

theorem repeated (h : ContMDiffAt J 𝓘(ℂ) ∞ F z) (n : ℕ) :
    ContMDiffAt J 𝓘(ℂ) ∞ (fun p : ℂ × X => iteratedDeriv n (fun t => F (t,p.2)) p.1) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact first ih

theorem hol_coeff {x : X} (h : ContMDiffAt J 𝓘(ℂ) ∞ F (0,x)) (n : ℕ) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun y => coeff n (fun t => F (t,y))) x := by
  exact contMDiffAt_const.mul ((repeated h n).comp x (contMDiffAt_const.prodMk contMDiffAt_id))

end Homogeneous
end
end ANNS.ChapterIV.JetTopology
