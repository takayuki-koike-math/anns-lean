module

public import ANNS.ChapterII.UnitBoundaryPull
public import ANNS.ChapterII.SmoothChernClass

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Local smooth logarithms and the integral derived boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech OrderedCech.TopologicalComparison OrderedCech.Comparison
open SmoothExponentialSequence
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}}

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (g : C(M,ℂˣ))
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x ↦ (g x).val))

def smoothSection : S (units E M).obj ⊤ :=
  ⟨fun x ↦ Additive.ofMul (g x.val),hg.comp contMDiff_subtypeVal⟩

theorem boundary_exp :
    connectingS (sequence_exact E M) 0
      ((BaseMap.atTop (units E M)).symm (smoothSection E g hg)) = UnitBoundary.δ g := by
  rw [← boundary_forget]
  exact congrArg (connectingS (ExponentialSequence.sequence_exact M) 0)
    (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens M)) (forgetUnits E M)
      (smoothSection E g hg))

theorem smooth_branches :
    ∃ (V : M → Opens M) (hv : iSup V = ⊤)
      (b : A (scalars E M) V 0) (a : A (GX M ℤ) V 1) (ha : d (GX M ℤ) V 1 a = 0),
      cm V (exponential E M) 0 b = augmentation (units E M) V (smoothSection E g hg) ∧
      cm V (incl E M) 1 a = d (scalars E M) V 0 b ∧
      kappa (GX M ℤ) 1 hv (cl a ha) = UnitBoundary.δ g := by
  have := exp_epi E M
  obtain ⟨V,hv,b,hb⟩ := lift_section (exponential E M) (smoothSection E g hg)
  obtain ⟨a,ha,he⟩ := shift_up (sequence_exact E M) b (by
    change d (units E M) V 0 (cm V (exponential E M) 0 b) = 0
    rw [hb]
    exact augmentation_closed _ _ _)
  exact ⟨V,hv,b,a,ha,hb,he.symm,
    (boundary_on_sections (sequence_exact E M) hv (smoothSection E g hg) b hb a ha he.symm).trans
      (boundary_exp E g hg)⟩

end ANNS.ChapterII.Primitive.LogForm
