module

public import ANNS.ChapterI.FrechetOpenMapping
public import ANNS.ChapterI.DualPairs
public import Mathlib.Tactic

/-! # I.8.49–53. A first countable vector space surjects only onto countable scalar products -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {I E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E]

/-- Any family of scalar coordinates bounded on a common neighborhood must
be finite if all values can be prescribed simultaneously. -/
theorem finite_bounded_coordinates (f : E →ₗ[ℂ] I → ℂ) (hf : Surjective f)
    {U : Set E} (hU : U ∈ 𝓝 (0:E)) :
    {i | ∀ x ∈ U, ‖f x i‖ < 1}.Finite := by
  classical
  let s : Set I := {i | ∀ x ∈ U, ‖f x i‖ < 1}
  by_contra hn
  let a : ℕ ↪ s := Set.Infinite.natEmbedding s hn
  let g : ℕ → I := fun n ↦ (a n).val
  have hg : Injective g := Subtype.val_injective.comp a.injective
  obtain ⟨x,hx⟩ := hf (Function.extend g (fun n ↦ (n:ℂ)) 0)
  have ht : Tendsto (fun t : ℂ ↦ t • x) (𝓝 0) (𝓝 0) := by
    have e : Tendsto (fun t : ℂ ↦ t • x) (𝓝 0) (𝓝 ((0:ℂ) • x)) :=
      (show Continuous (fun t : ℂ ↦ t • x) by fun_prop).continuousAt
    rwa [zero_smul] at e
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (ht hU)
  let t : ℂ := (ε/2:ℝ)
  have he : ‖t‖ = ε/2 := by simp [t, hε.le]
  have hm : t • x ∈ U := hs (by rw [Metric.mem_ball,dist_zero_right,he]; linarith)
  obtain ⟨n,hN⟩ := exists_nat_gt (1 / ‖t‖)
  have hp : 0 < ‖t‖ := by rw [he]; positivity
  have hb := (a n).property (t • x) hm
  change ‖f (t • x) (g n)‖ < 1 at hb
  rw [map_smul,Pi.smul_apply,hx,hg.extend_apply,norm_smul,Complex.norm_natCast] at hb
  exact hb.not_ge ((div_lt_iff₀' hp).mp hN).le

theorem countable_coordinates [FirstCountableTopology E]
    (f : E →L[ℂ] I → ℂ) (hf : Surjective f) : Countable I := by
  obtain ⟨U,hU⟩ := (𝓝 (0:E)).exists_antitone_basis
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n ↦
    (finite_bounded_coordinates f.toLinearMap hf (hU.mem n)).countable)).mono ?_
  intro i _
  have h : ∀ᶠ x in 𝓝 (0:E), ‖f x i‖ < 1 :=
    ((continuous_apply i).comp f.continuous).norm.continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨n,_,he⟩ := hU.toHasBasis.mem_iff.mp h
  exact mem_iUnion.mpr ⟨n, fun x hx ↦ he hx⟩

end ANNS.FullTestDuality
