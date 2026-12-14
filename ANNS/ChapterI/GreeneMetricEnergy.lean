module

public import ANNS.ChapterI.GreeneDualEnergy
public import ANNS.ChapterI.GreeneMetricEquation

/-! # Energy on a manifold and the coordinate formula for its density
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable (n) in
def gradient (f : M → ℝ) (p : M) : TangentSpace 𝓘(ℝ,Chart n) p :=
  (InnerProductSpace.toDual ℝ _).symm (mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) f p)

variable (n) in
def energy (f g : M → ℝ) (p : M) : ℝ :=
  mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) g p (gradient n f p)

theorem gradient_dual (f : M → ℝ) (p : M) (v : TangentSpace 𝓘(ℝ,Chart n) p) :
    inner ℝ (gradient n f p) v = mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) f p v :=
  InnerProductSpace.toDual_symm_apply

variable (n) in
theorem energy_inner (f g : M → ℝ) (p : M) :
    energy n f g p = inner ℝ (gradient n g p) (gradient n f p) :=
  (gradient_dual _ _ _).symm

variable (n) in
theorem energy_symm (f g : M → ℝ) (p : M) : energy n f g p = energy n g f p := by
  rw [energy_inner,real_inner_comm,energy_inner]

theorem rd_chart (hy : y ∈ (chartAt (Chart n) a).target) (hf : MDifferentiableAt 𝓘(ℝ,Chart n) 𝓘(ℝ) f ((chartAt (Chart n) a).symm y))
    (i : Fin n) : rd i (f ∘ (chartAt (Chart n) a).symm) y =
      mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) f ((chartAt (Chart n) a).symm y)
        (tangentFrame (inverseTangentEquiv (chartAt (Chart n) a) (chart_mem_maximalAtlas a) hy) i) := by
  have he := mfderiv_comp y hf
    ((chart_mdifferentiable (chartAt (Chart n) a) (chart_mem_maximalAtlas a)).symm.mdifferentiableAt hy)
  rw [mfderiv_eq_fderiv] at he
  exact congrArg (fun L ↦ L (Pi.basisFun ℝ (Fin n) i)) he

theorem energy_chart (hy : y ∈ (chartAt (Chart n) a).target)
    (hf : MDifferentiableAt 𝓘(ℝ,Chart n) 𝓘(ℝ) f ((chartAt (Chart n) a).symm y))
    (hg : MDifferentiableAt 𝓘(ℝ,Chart n) 𝓘(ℝ) g ((chartAt (Chart n) a).symm y)) :
    energy n f g ((chartAt (Chart n) a).symm y) =
      (chartOp n a).energy (f ∘ (chartAt (Chart n) a).symm) (g ∘ (chartAt (Chart n) a).symm) y := by
  let L := inverseTangentEquiv (chartAt (Chart n) a) (chart_mem_maximalAtlas a) hy
  have he : gram n a y = Matrix.gram ℝ (tangentFrame L) := gram_formula hy
  simp only [Divergence.energy,rd_chart hy hf,rd_chart hy hg]
  exact dual_energy L he (gram_pos hy) (mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) f _) (mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) g _)


end Beltrami

end ANNS.GreeneWu
