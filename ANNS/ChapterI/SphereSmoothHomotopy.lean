module

public import ANNS.ChapterI.SmoothHomotopy
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth homotopies with sphere targets, an unconditional case of I.8.13

The neighborhood retraction is constructed as radial normalization on the actual
punctured ambient space. No tubular-neighborhood or Whitney theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Metric
open scoped ContDiff Topology Manifold

namespace ANNS.SphereSmoothHomotopy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def punctured : TopologicalSpace.Opens F :=
  ⟨{x | x ≠ 0},isOpen_ne⟩

theorem normalize_mem (x : punctured (F := F)) :
    ‖x.val‖⁻¹ • x.val ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)

def normalize (x : punctured (F := F)) : sphere (0 : F) 1 :=
  ⟨‖x.val‖⁻¹ • x.val,normalize_mem x⟩

def inclusion (y : sphere (0 : F) 1) : punctured (F := F) :=
  ⟨y.val,ne_zero_of_mem_unit_sphere y⟩

theorem normalize_inclusion (y : sphere (0 : F) 1) : normalize (inclusion y)=y := by
  apply Subtype.ext
  change ‖y.val‖⁻¹ • y.val=y.val
  rw [mem_sphere_zero_iff_norm.mp y.property,inv_one,one_smul]

variable {n : ℕ} [Fact (Module.finrank ℝ F=n+1)]

theorem smooth_inclusion :
    ContMDiff (𝓡 n) 𝓘(ℝ,F) ∞ (inclusion (F := F)) := by
  apply (ContMDiff.subtypeVal_comp_iff punctured inclusion).mp
  exact contMDiff_coe_sphere

theorem smooth_normalize :
    ContMDiff 𝓘(ℝ,F) (𝓡 n) ∞ (normalize (F := F)) := by
  have hn : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞
      (fun x : punctured (F := F) ↦ ‖x.val‖) := by
    intro x
    exact (contDiffAt_norm ℝ x.property).contMDiffAt.comp x (contMDiff_subtypeVal x)
  exact (hn.inv₀ (fun x ↦ norm_ne_zero_iff.mpr x.property)).smul
    contMDiff_subtypeVal |>.codRestrict_sphere normalize_mem

/-- I.8.13 for sphere targets, using the explicit radial retraction. -/
theorem exists_smooth {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space M]
    (y₀ : sphere (0 : F) 1) {f g : C(M,sphere (0 : F) 1)}
    (hf : ContMDiff 𝓘(ℝ,E) (𝓡 n) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) (𝓡 n) ∞ g)
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → sphere (0 : F) 1,
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) (𝓡 n) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) :=
  SmoothHomotopy.exists_smooth_of_open_retraction punctured inclusion
    smooth_inclusion normalize smooth_normalize normalize_inclusion y₀ hf hg H

end ANNS.SphereSmoothHomotopy
