module

public import ANNS.ChapterI.GreeneAvoidManifold

/-! # Generic simultaneous cuts for a locally finite cover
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

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

namespace RoomCover
variable {n : ℕ} [ChartedSpace (Chart n) M] (C : RoomCover n M)


def weight (i : C.Index) (x : M) := C.level i x * (1 - C.level i x)
def numerator (i : C.Index) (x : M) := 2 * C.level i x - 1
def score (u : C.Index → ℝ) (i : C.Index) (x : M) := C.numerator i x - u i * C.weight i x

theorem score_continuous (u : C.Index → ℝ) (i : C.Index) : Continuous (C.score u i) := by
  have h := (C.test i).smooth.continuous
  exact ((continuous_const.mul h).sub continuous_const).sub
    (continuous_const.mul (h.mul (continuous_const.sub h)))

theorem outside (u : C.Index → ℝ) (i : C.Index) {x : M} (hx : x ∉ C.domain i) :
    C.score u i x = -1 := by
  have hz : C.level i x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ hx ((C.test i).support h))
  simp [score,numerator,weight,hz]

theorem positive (u : C.Index → ℝ) (x : M) : ∃ i,0 < C.score u i x := by
  obtain ⟨i,h⟩ := C.covers x
  exact ⟨i,by norm_num [score,numerator,weight,h]⟩

theorem weight_ne_zero (u : C.Index → ℝ) {i : C.Index} {x : M} (h : C.score u i x = 0) :
    C.weight i x ≠ 0 := by
  intro he
  simp only [score,he,mul_zero,sub_zero,numerator] at h
  unfold weight at he
  rcases mul_eq_zero.mp he with h1|h1 <;> linarith

def Regular (u : C.Index → ℝ) : Prop :=
  ∀ s : Finset C.Index,∀ x, (∀ i ∈ s,C.score u i x = 0) → s.card ≤ n

variable [IsManifold 𝓘(ℝ,Chart n) ∞ M] [SecondCountableTopology M]

theorem regular : ∃ u,C.Regular u := by
  suffices h : ∀ᶠ u in residual (C.Index → ℝ),C.Regular u from
    (dense_of_mem_residual h).nonempty
  unfold Regular
  apply eventually_countable_forall.mpr
  intro s
  by_cases h : s.card ≤ n
  · exact Eventually.of_forall fun _ _ _ ↦ h
  let W := ⋂ i : s,{x | C.weight i.val x ≠ 0}
  let a (x : M) (i : s) := C.numerator i.val x / C.weight i.val x
  have hw (i) : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (C.weight i) := (C.test i).smooth.mul
    (contMDiff_const.sub (C.test i).smooth)
  have ho : IsOpen W := isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (hw i.val).continuous continuous_const
  have ha : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ,s → ℝ) ∞ a W := by
    apply contMDiffOn_pi_module_iff.mpr
    intro i
    exact ((contMDiff_const.mul (C.test i.val).smooth).sub contMDiff_const).contMDiffOn.div₀
      (hw _).contMDiffOn (fun _ hx ↦ mem_iInter.mp hx i)
  filter_upwards [avoid_open s (lt_of_not_ge h) ho ha] with u hu
  intro x hx
  exfalso
  apply hu
  refine ⟨x,mem_iInter.mpr (fun i ↦ C.weight_ne_zero u (hx _ i.property)),?_⟩
  exact funext fun i ↦ (div_eq_iff (C.weight_ne_zero u (hx _ i.property))).mpr
    (sub_eq_zero.mp (hx _ i.property))

end RoomCover

end ANNS.GreeneWu
