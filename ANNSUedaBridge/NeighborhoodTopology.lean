module

public import ANNSUedaBridge.CechFinal
public import ANNSUedaBridge.PanelContinuity

/-! # ANNS IV.2.27. IV.1.39 and the final topology on degree-one analytic germ cohomology. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

/-- IV.1.39 and (278), for the structure sheaf in degree one. One may use
any fixed family of finite Čech covers, in particular the shrinking Stein covers. -/
@[instance_reducible] def topology : TopologicalSpace (convergent C).HOne :=
  finalTopology (G := fun i => ↥(P i).cycles) (fun i => (P i).toGerm)

theorem group : @IsTopologicalAddGroup (convergent C).HOne (topology P) _ :=
  additive (G := fun i => ↥(P i).cycles) (fun i => (P i).toGerm)

theorem convex : let _ := topology P; PolynormableSpace ℂ (convergent C).HOne := by
  let _ := topology P
  exact polynormable (G := fun i => ↥(P i).cycles) (fun i => (P i).toGerm)

theorem continuous_map (i : ι) :
    let _ := topology P; Continuous (P i).toGerm := by
  let _ := topology P
  exact continuous_leg (G := fun j => ↥(P j).cycles) (fun j => (P j).toGerm) i

theorem continuous_iff {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (f : (convergent C).HOne →ₗ[ℂ] F) :
    let _ := topology P; Continuous f ↔ ∀ i,Continuous (f.comp (P i).toGerm) := by
  let _ := topology P
  exact final_iff (G := fun i => ↥(P i).cycles) (fun i => (P i).toGerm) f

end Families

end
end ANNS.ChapterIV.JetTopology
