module

public import ANNS.ChapterI.GreeneSolverSources

/-! # Continuous first derivatives of the chosen local Poisson solutions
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

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

variable {D : Compacts (Chart n)} (S : P.Solver D)
    {u : SmoothSupported.Space D → Chart n → ℝ}

theorem Solver.evaluate (ho : IsOpen U) (hx : x ∈ U)
    (hu : ∀ b,ContDiffOn ℝ ∞ (u b) U)
    (hr : ∀ b,∀ f : Chart n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        charge volume (S.op (source D b)) f = ∫ y,u b y * f y) :
    ∃ T : SmoothSupported.Space D →L[ℝ] ℝ,∀ b,T b = u b x := by
  let : BaireSpace (SmoothSupported.Space D) := stage_baire D
  refine eval_of_integrals volume u x (fun b ↦ (hu b).continuousOn.continuousAt
    (ho.mem_nhds hx)) ?_
  intro V hV
  obtain ⟨W,hw,hw',hx'⟩ := mem_nhds_iff.mp (inter_mem hV (ho.mem_nhds hx))
  obtain ⟨a,ha,hc,ht,h1⟩ := real_cutoff hw' (singleton_subset_iff.mpr hx') isCompact_singleton
  let f := fun y ↦ a y ^ 2
  have hf : ContDiff ℝ ∞ f := ha.pow 2
  have hF : HasCompactSupport f := hc.comp_left (g := fun t ↦ t^2) (by simp)
  have hv : tsupport f ⊆ V ∩ U :=
    ((comp_support (fun t ↦ t^2) (by simp) a).trans ht).trans hw
  have hp : ∀ y,0 ≤ f y := fun _ ↦ sq_nonneg _
  have hi := hf.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) (x := x) hF hp (by simp [f,(h1 x (mem_singleton _)).eq_of_nhds])
  refine ⟨f,hf.continuous.integrable_of_hasCompactSupport hF,hp,hi,
    (subset_tsupport _).trans (hv.trans inter_subset_left),fun b ↦ ?_,?_⟩
  · exact (real_smooth_global ho ((hu b).mul hf.contDiffOn)
      (tsupport_mul_subset_right.trans (hv.trans inter_subset_right))).continuous.integrable_of_hasCompactSupport hF.mul_left
  · let L := (innerSL ℝ (ltwo volume f)).comp (S.op.comp (source D))
    refine ⟨L,fun b ↦ ?_⟩
    change inner ℝ (ltwo volume f) (S.op (source D b)) = _
    rw [real_inner_comm]
    exact hr b f hf hF (hv.trans inter_subset_right)

include S in
theorem Solver.jet (h : P.Good U) (ho : IsOpen U) (hU : U ⊆ D)
    (hx : x ∈ U) (v : Chart n) :
    ∃ (u : SmoothSupported.Space D → Chart n → ℝ) (T : SmoothSupported.Space D →L[ℝ] ℝ),
      ∀ b,ContDiffOn ℝ ∞ (u b) U ∧ EqOn (P.weighted (u b)) (fun y ↦ (b y).re) U ∧
        T b = fderiv ℝ (u b) x v := by
  let : BaireSpace (SmoothSupported.Space D) := stage_baire D
  choose u hu he hr using S.smooth h ho hU
  obtain ⟨T,hT⟩ := derivative_of_evals u x v
    (fun b ↦ ((hu b).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    (Filter.mem_of_superset (ho.mem_nhds hx) fun _ hy ↦ S.evaluate ho hy hu hr)
  exact ⟨u,T,fun b ↦ ⟨hu b,he b,hT b⟩⟩

end Divergence

end ANNS.GreeneWu
