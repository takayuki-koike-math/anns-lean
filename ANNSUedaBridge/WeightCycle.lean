module

public import ANNSUedaBridge.WeightConvergence

/-! # ANNS IV.3.3. Expansion in the Fréchet space of Čech cocycles. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric Homogeneous
open scoped ContDiff Manifold
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens X} {x : X} {n : ℕ}

open Functions
open scoped Functions Panels
namespace Dilation
variable (d : Dilation C)

variable {D : Panels C}

/-- No solutions are chosen in the construction of the coefficient cocycle. -/
def component (u : D.cycles) (n : ℕ) : (d.shrink D).cycles := by
  let v : (d.shrink D).Edges :=
    fun i j => d.part n (d.pair_tube _ _) (u.val i j)
  refine ⟨v,?_⟩
  intro i j k x hi hj hk
  exact d.part_add n (u.val i j) (u.val j k) (u.val i k)
    (fun y hy hz _ => u.property i j k y hy.1 hy.2 hz.2)
    (d.pair_tube _ _) (d.pair_tube _ _) (d.pair_tube _ _)
      (x := x) ⟨hi,hj⟩ ⟨hj,hk⟩ ⟨hi,hk⟩

theorem component_at (u : D.cycles) (n : ℕ) (i j : Fin D.size)
    (hi : x ∈ d.tube (D.patch i)) (hj : x ∈ d.tube (D.patch j)) :
    (d.shrink D).atPoint i j x hi hj (d.component u n).val =
      d.weight n (lift (u.val i j).val) x := rfl

/-- All finite sums converge in the space of cocycles on a single smaller cover. -/
theorem expansion (u : D.cycles) : HasSum (d.component u) ((d.refines D).pull u) := by
  have h : HasSum (fun n => (d.component u n).val) ((d.refines D).pull u).val :=
    Pi.hasSum.mpr (fun i => Pi.hasSum.mpr (fun j =>
      d.converges (u.val i j) (d.pair_tube _ _)))
  unfold HasSum at *
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  simpa only [comp_def,Submodule.coe_sum] using h

end Dilation
end
end ANNS.ChapterIV.JetTopology
