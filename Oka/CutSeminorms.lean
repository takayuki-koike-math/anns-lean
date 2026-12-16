module

public import Oka.CutInvariant
public import Oka.GrauertSums
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Group.Completion

/-! The Banach probes required by the summation argument exist on every complete Hausdorff locally convex metrizable real vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Summation
variable {E : Type} [AddCommGroup E]



theorem uniform_group [MetricSpace E] [IsIsometricVAdd E E] : IsUniformAddGroup E := by
  constructor
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  refine ⟨ε/2,half_pos he,?_⟩
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  rw [Prod.dist_eq,max_lt_iff] at h
  have a : dist (x-y) (z-y) = dist x z := by
    rw [← dist_add_left y,add_comm y,sub_add_cancel,add_comm y,sub_add_cancel]
  have b : dist (z-y) (z-w) = dist y w := by
    rw [← dist_add_left (y+w-z)]
    rw [show y+w-z+(z-y) = w by abel,show y+w-z+(z-w) = y by abel,dist_comm]
  exact (dist_triangle (x-y) (z-y) (z-w)).trans_lt (by
    rw [a,b]; exact add_halves ε ▸ add_lt_add h.1 h.2)

variable [Module ℝ E]

structure CompletionProbe (p : Seminorm ℝ E) where
  T : Type
  ng : NormedAddCommGroup T
  comp : CompleteSpace T
  j : E →+ T
  norm : ∀ x, ‖j x‖ = p x

attribute [instance] CompletionProbe.ng CompletionProbe.comp

def completionProbe (p : Seminorm ℝ E) : CompletionProbe p := by
  let _ := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let j : E →+ UniformSpace.Completion E := {
    toFun := fun x => x
    map_zero' := UniformSpace.Completion.coe_zero
    map_add' := UniformSpace.Completion.coe_add }
  exact ⟨_,inferInstance,inferInstance,j,fun x => UniformSpace.Completion.norm_coe x⟩

variable [MetricSpace E] [IsTopologicalAddGroup E] [IsIsometricVAdd E E]
  [CompleteSpace E] [PolynormableSpace ℝ E]

theorem exists_probes : ∃ P : Probes E,
    ∀ i (r : ℝ) (x : E), 0 ≤ r → ‖P.j (r • x) i‖ = r * ‖P.j x i‖ := by
  let I := {p : Seminorm ℝ E // Continuous p}
  let c (i : I) := completionProbe i.val
  let T := ∀ i : I, (c i).T
  let j : E →+ T := {
    toFun := fun x i => (c i).j x
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  have eq (i : I) (x y : E) : dist (j x i) (j y i) = i.val (x-y) := by
    rw [dist_eq_norm]
    exact (congrArg (‖·‖) (map_sub (c i).j x y).symm).trans ((c i).norm _)
  have hc : Continuous j := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε he
    simp only [eq]
    exact ((i.property.comp (continuous_id.sub continuous_const)).tendsto x).eventually
      (gt_mem_nhds (by simpa using he))
  have hi : Topology.IsInducing j := by
    apply Topology.isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (tendsto_iff_comap.mp (hc.tendsto x)) ?_
    intro s hs
    have h : (fun y => y + x) ⁻¹' s ∈ 𝓝 (0:E) :=
      (show Continuous (fun y => y + x) from continuous_id.add continuous_const).continuousAt
        (by simpa using hs)
    obtain ⟨p,hp,he⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp h
    let i : I := ⟨p,hp⟩
    refine mem_comap.mpr ⟨_,(continuous_apply i).tendsto (j x)
      (Metric.ball_mem_nhds _ one_pos),?_⟩
    intro y hy
    have hh : dist (j y i) (j x i) < 1 := hy
    rw [eq] at hh
    have hm := he (show y-x ∈ p.ball 0 1 by rw [Seminorm.mem_ball,sub_zero]; exact hh)
    simpa only [id,mem_preimage,sub_add_cancel] using hm
  let _ := uniform_group (E := E)
  have hu : IsUniformInducing j := AddMonoidHom.isUniformInducing_of_isInducing hi
  refine ⟨⟨I,fun i => (c i).T,fun i => (c i).ng,fun i => (c i).comp,j,
    ⟨hi.isEmbedding,hu.isComplete_range.isClosed⟩⟩,?_⟩
  intro i r x hr
  change ‖(c i).j (r • x)‖ = r * ‖(c i).j x‖
  rw [(c i).norm,(c i).norm,map_smul_eq_mul,Real.norm_of_nonneg hr]

end Oka.Grauert.Cut
