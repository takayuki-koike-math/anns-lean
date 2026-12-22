module

public import ANNSUedaBridge.CylinderAdditive

/-! # ANNS III.3.12. An estimate stable under summable superposition. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


/-- H solves ∂̄H = F with ∂H = G, is periodic and tends to a
constant at the upper end. Bounds are independent of the period. -/
structure Response (A M : ℝ) (F G H : ℂ → ℂ) : Prop where
  in_bound : ∀ z, ‖F z‖ ≤ M
  out_bound : ∀ z, ‖G z‖ ≤ 3*M
  bound : ∀ z, ‖H z‖ ≤ 4*M
  input : Continuous F
  output : Continuous G
  period : Periodic H (A : ℂ)
  diff : ∀ z, HasFDerivAt H (jac (G z) (F z)) z
  limit : ∃ c : ℂ, Tendsto H topEnd (𝓝 c)

theorem Response.cont (d : Response A M F G H) : Continuous H :=
  continuous_iff_continuousAt.mpr fun z => (d.diff z).continuousAt

theorem Response.mono (d : Response A M F G H) (h : M ≤ N) : Response A N F G H :=
  ⟨fun z => (d.in_bound z).trans h,
    fun z => (d.out_bound z).trans (by gcongr),
    fun z => (d.bound z).trans (by gcongr),d.input,d.output,d.period,d.diff,d.limit⟩

theorem Response.sum {u : ι → ℝ} {R : ι → ℂ → ℂ}
    (hu : Summable u) (d : ∀ i, Response A (u i) (P i) (Q i) (R i)) :
    Response A (∑' i, u i) (fun z => ∑' i, P i z) (fun z => ∑' i, Q i z)
      (fun z => ∑' i, R i z) := by
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,
    continuous_tsum (fun i => (d i).input) hu (fun i => (d i).in_bound),
    continuous_tsum (fun i => (d i).output) (hu.mul_left 3) (fun i => (d i).out_bound),?_,
    jac_deriv_sum hu (fun i => (d i).in_bound) (fun i => (d i).out_bound)
      (fun i => (d i).bound) (fun i => (d i).diff),?_⟩
  · have h : Summable (fun i => P i z) := .of_norm_bounded hu (fun i => (d i).in_bound z)
    exact (norm_tsum_le_tsum_norm h.norm).trans
      (h.norm.tsum_le_tsum (fun i => (d i).in_bound z) hu)
  · exact (sum_bound hu (fun i => (d i).out_bound z)).2
  · exact (sum_bound hu (fun i => (d i).bound z)).2
  · exact fun z => tsum_congr fun i => (d i).period z
  · choose c hc using fun i => (d i).limit
    exact ⟨∑' i, c i,tendsto_tsum_of_dominated_convergence (hu.mul_left 4) hc
      (Eventually.of_forall fun z i => (d i).bound z)⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
