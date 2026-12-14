module

public import ANNS.ChapterI.EmbeddedBoundaryCharts

/-! # Change of variables up to the boundary in arbitrary codimension

Relative unique differentiability of the closed half-space compares any
smooth extensions. In particular no derivative of a discontinuous extension
by zero across the boundary is used.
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

namespace ANNS.EmbeddedBoundary.Patch
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable (P Q : Patch E Y n)

theorem unique_overlap : UniqueDiffOn ℝ (P.overlap Q) := by
  have hh : UniqueDiffOn ℝ (halfSpace (0 : Fin (n+1))) := by
    apply uniqueDiffOn_convex (convex_halfSpace_ge
      (f := fun x : Model n ↦ x 0) ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩ 0)
    refine ⟨fun _ ↦ 1,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((isOpen_lt continuous_const (continuous_apply (0 : Fin (n+1)))).mem_nhds
      (show (0 : ℝ) < (fun _ : Fin (n+1) ↦ (1 : ℝ)) 0 from zero_lt_one))
      (fun _ h ↦ le_of_lt h)
  rw [overlap_eq]
  exact fun _ hx ↦ (hh _ hx.1).inter ((P.overlap_open Q).mem_nhds hx.2)

theorem param_diff {x : Model n} (hx : x ∈ P.domain) :
    MDifferentiableAt 𝓘(ℝ,Model n) 𝓘(ℝ,E) P.param x :=
  (P.smooth.mdifferentiableOn (by simp)).mdifferentiableAt (P.open_domain.mem_nhds hx)

theorem pullback_change {p : ℕ} (η : Section (E := E) (M := M) p)
    {x : Model n} (hx : x ∈ P.overlap Q) :
    pullback P.param η x =
      (pullback Q.param η (P.change Q x)).compContinuousLinearMap
        (fderiv ℝ (P.change Q) x) := by
  let F := Q.param ∘ P.change Q
  have hd := Q.param_diff (P.change_maps Q hx).1.1
  have he := (P.change_diff Q hx).mdifferentiableAt
  have hu := (uniqueMDiffOn_iff_uniqueDiffOn.mpr (P.unique_overlap Q)) _ hx
  have H := mfderivWithin_congr (I := 𝓘(ℝ,Model n)) (I' := 𝓘(ℝ,E))
    (f₁ := F) (f := P.param) (s := P.overlap Q)
    (fun _ hy ↦ P.change_param Q hy) (P.change_param Q hx)
  have hf : MDifferentiableAt 𝓘(ℝ,Model n) 𝓘(ℝ,E) F x := hd.comp x he
  rw [mfderivWithin_eq_mfderiv hu hf,mfderivWithin_eq_mfderiv hu (P.param_diff hx.1.1)] at H
  have H1 : pullback F η x = pullback P.param η x := by
    unfold pullback
    rw [H]
    erw [show F x=P.param x from P.change_param Q hx]
    rfl
  rw [← H1]
  unfold F pullback
  rw [mfderiv_comp x hd he,mfderiv_eq_fderiv]
  rfl

def value (η : Section (E := E) (M := M) (n+1)) (x : Model n) : ℂ :=
  P.sign • pullback P.param η x (frame n)

theorem value_change (h : P.Agrees Q) (η : Section (E := E) (M := M) (n+1))
    {x : Model n} (hx : x ∈ P.overlap Q) :
    P.value η x = |(fderiv ℝ (P.change Q) x).det| • Q.value η (P.change Q x) := by
  unfold value
  rw [P.pullback_change Q η hx]
  have H : ((pullback Q.param η (P.change Q x)).compContinuousLinearMap
      (fderiv ℝ (P.change Q) x)) (frame n) =
      (fderiv ℝ (P.change Q) x).det • pullback Q.param η (P.change Q x) (frame n) :=
    by
    have hb : frame n = ⇑(Pi.basisFun ℝ (Fin (n+1))) := by
      funext i
      rw [Pi.basisFun_apply]
      rfl
    rw [hb]
    exact OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
      (pullback Q.param η (P.change Q x)).toAlternatingMap
      (fderiv ℝ (P.change Q) x).toLinearMap
  rw [H,smul_smul,smul_smul,h x hx]

theorem integral_overlap (h : P.Agrees Q) (η : Section (E := E) (M := M) (n+1)) :
    (∫ x in P.overlap Q,P.value η x) = ∫ y in Q.overlap P,Q.value η y := by
  rw [← P.image_change Q,integral_image_eq_integral_abs_det_fderiv_smul volume
    (P.measurable_overlap Q) (f' := fderiv ℝ (P.change Q))
    (fun _ hx ↦ (P.change_diff Q hx).hasFDerivAt.hasFDerivWithinAt) (P.change_left Q).injOn]
  exact setIntegral_congr_fun (P.measurable_overlap Q) fun _ hx ↦ P.value_change Q h η hx

end ANNS.EmbeddedBoundary.Patch
