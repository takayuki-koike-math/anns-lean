module

public import ANNS.ChapterIII.GrauertSine
public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.PshHessian
public import ANNS.ChapterIII.PshOpenAtlas

/-! # ANNS III.2.190. Local smoothness and Levi semipositivity of the exact logarithmic potential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Plurisubharmonic Plurisubharmonic.Chain Jet
variable {z : H 2}

def axis : H 2 →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 0)
def potential (a b : ℝ) : T → ℝ := barrier a b ∘ height a

theorem strip_open (a b : ℝ) : IsOpen (strip a b) := isOpen_Ioo.preimage axis.continuous

theorem local_value (θ : ℝ) (j : b ≤ a+1) (h : z ∈ strip a b) :
    potential a b (πθ θ z) = barrier a b (axis z) := by
  have t : πθ θ z ∈ level (axis z) := rfl
  exact congrArg (barrier a b) (at_level j h t)

theorem formula (θ : ℝ) (j : b ≤ a+1) (h : z ∈ strip a b) :
    potential a b (πθ θ z) =
      -Real.log (Real.sin (Real.pi * ((z 0).re-a) / (b-a)) ^ 2) := by
  rw [local_value θ j h]
  unfold barrier sine angle scale
  rw [div_mul_eq_mul_div]
  rfl

theorem strip_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (barrier a b ∘ axis) (strip a b) :=
  fun z hz => ((barrier_smooth (x:=axis z) hz).comp z axis.contDiff.contDiffAt).contDiffWithinAt

theorem strip_psh (a b : ℝ) : Psh (strip a b) (Plane.ofReal (barrier a b ∘ axis)) := by
  have hf : ContDiffOn ℝ 2 (barrier a b ∘ axis) (strip a b) :=
    (strip_smooth a b).of_le (by simp)
  rw [proposition_2_81 (strip_open _ _) hf]
  intro z hz
  apply (psd (hf.contDiffAt ((strip_open _ _).mem_nhds hz))).mpr
  intro v
  have d : ContDiffAt ℝ 2 (barrier a b) (axis z) :=
    (barrier_smooth (x:=axis z) hz).of_le (by simp)
  rw [quad_real]
  have l (w : H 2) : 0 ≤ sndD (barrier a b ∘ axis) z w w := by
    rw [sndD_comp (f:=⇑axis) d axis.contDiff.contDiffAt,sndD_linear,map_zero,
      zero_add,second_scalar d]
    exact mul_nonneg (second_pos hz).le (mul_self_nonneg _)
  exact div_nonneg (add_nonneg (l _) (l _)) (by norm_num)

theorem smooth (θ : ℝ) (j : b ≤ a+1) :
    (torusAtlas θ).RealCOn ∞ (potential a b) (band a b) := by
  intro y hy
  rw [← range_strip θ a b] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  apply (Atlas.realC_iff (admitted θ z) (source θ z)).mpr
  change ContDiffAt ℝ ∞ (potential a b ∘ ((cover θ).liftChart z).symm)
    ((cover θ).liftChart z (πθ θ z))
  rw [apply_projection,(cover θ).liftChart_symm]
  apply ((strip_smooth a b).contDiffAt ((strip_open _ _).mem_nhds hz)).congr_of_eventuallyEq
  exact ((strip_open _ _).eventually_mem hz).mono fun _ hw => local_value θ j hw

theorem psh (θ : ℝ) (j : b ≤ a+1) :
    (torusAtlas θ).PshOn (Plane.ofReal (potential a b)) (band a b) := by
  intro y hy
  rw [← range_strip θ a b] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  apply (Atlas.psh_iff (admitted θ z) (source θ z)).mpr
  refine ⟨strip a b,strip_open _ _,?_,?_⟩
  · change (cover θ).liftChart z (πθ θ z) ∈ strip a b
    rwa [apply_projection]
  change Psh _ (Plane.ofReal (potential a b) ∘ ((cover θ).liftChart z).symm)
  rw [(cover θ).liftChart_symm]
  exact (strip_psh a b).congr (strip_open _ _) fun w hw =>
    congrArg ((↑) : ℝ → WithBot ℝ) (local_value θ j hw).symm

end ANNS.ChapterIII.GrauertTorus
