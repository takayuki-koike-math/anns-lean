module

public import ANNS.ChapterI.TripleFrameConnection

/-! # I.8.22. Transitivity and uniqueness for the inhomogeneous gauge law -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

open ConnectionForms
set_option synthInstance.maxHeartbeats 200000
local notation "G" => C.frameChange C
local notation "R" => C.reverseFrameChange C
local notation "e" => C.mixedTransition C
local notation "Ω" => OneForm E (Fin r → ℂ)
local instance oneNormTrans : NormedAddCommGroup Ω := inferInstance
local instance oneRealTrans : NormedSpace ℝ Ω := inferInstance

def Relates (j k : C.Index) (y : E) (P Q : Ω) : Prop :=
  ∀ u, fderiv ℝ (G j k) y u + (P u).comp (G j k y) =
    (G j k y).comp (Q (fderiv ℝ (e j k) y u))

theorem edge_differentiable (j k : C.Index) {y : E} (hy : y ∈ (e j k).source) :
    DifferentiableAt ℝ (e j k) y ∧ DifferentiableAt ℝ (G j k) y := by
  have hh := (e j k).open_source.mem_nhds hy
  have he : ContDiffOn ℝ ∞ (e j k) (e j k).source :=
    SmoothChartLocalLp.transition_smooth _ _ (C.chart_smooth j) (C.chart_smooth k)
  exact ⟨(he.contDiffAt hh).differentiableAt (by simp),
    ((C.frameChange_smooth C j k).contDiffAt hh).differentiableAt (by simp)⟩

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem relates_unique (j k : C.Index) {y : E} (hy : y ∈ (e j k).source) {P P' Q : Ω}
    (h : C.Relates j k y P Q) (h' : C.Relates j k y P' Q) : P = P' := by
  apply ContinuousLinearMap.ext
  intro u
  have he := add_left_cancel ((h u).trans (h' u).symm)
  apply ContinuousLinearMap.ext
  intro v
  have hi : G j k y (R j k y v) = v := DFunLike.congr_fun (C.frameChange_comp_reverse C j k hy) v
  have hh := DFunLike.congr_fun he (R j k y v)
  simp only [ContinuousLinearMap.comp_apply,hi] at hh
  exact hh

theorem relates_trans (j k i : C.Index) {y : E} (hy : y ∈ (e j k).source)
    (hi : (C.chart j).symm y ∈ (C.chart i).source) {P Q S : Ω}
    (h : C.Relates j k y P Q) (h' : C.Relates k i (e j k y) Q S) :
    C.Relates j i y P S := by
  have hj : y ∈ (e j i).source := ⟨hy.1,hi⟩
  have hh : e j k y ∈ (e k i).source := by
    refine ⟨((e j k).mapsTo hy).1,?_⟩
    change (C.chart k).symm (e j k y) ∈ (C.chart i).source
    rw [C.mixedTransition_inverse C j k hy];exact hi
  have h1 := (e j k).open_source.mem_nhds hy
  have h2 := (e j i).open_source.mem_nhds hj
  have ht : e j i =ᶠ[𝓝 y] ((e k i) ∘ (e j k)) := by
    filter_upwards [h1] with z hz
    exact congrArg (C.chart i) (C.mixedTransition_inverse C j k hz).symm
  have hg : G j i =ᶠ[𝓝 y] (fun z ↦ (G j k z).comp (G k i (e j k z))) := by
    filter_upwards [h1,h2] with z hz hz'
    exact (C.triple_frame j k i hz hz'.2).1.symm
  obtain ⟨hd,hg'⟩ := C.edge_differentiable _ _ hy
  obtain ⟨hd',hf⟩ := C.edge_differentiable _ _ hh
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hdg := (realComposition (Fin r → ℂ)).hasFDerivAt_of_bilinear hg'.hasFDerivAt
    (hf.hasFDerivAt.comp y hd.hasFDerivAt)
  have der := congrArg (fun T : Ω ↦ T u v) hdg.fderiv
  change fderiv ℝ (fun z ↦ (G j k z).comp (G k i (e j k z))) y u v =
    G j k y (fderiv ℝ (G k i) (e j k y) (fderiv ℝ (e j k) y u) v) +
    fderiv ℝ (G j k) y u (G k i (e j k y) v) at der
  rw [hg.fderiv_eq,ht.fderiv_eq,fderiv_comp y hd' hd,hg.eq_of_nhds]
  have a := DFunLike.congr_fun (h u) (G k i (e j k y) v)
  have b := DFunLike.congr_fun (h' (fderiv ℝ (e j k) y u)) v
  simp only [add_apply,ContinuousLinearMap.comp_apply] at a b ⊢
  rw [der,add_assoc,a,← map_add,b]

end ANNS.SmoothBundle.CoordinateCover
