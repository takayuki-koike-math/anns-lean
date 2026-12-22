module

public import ANNSUedaBridge.WeightBoundary
public import ANNSUedaBridge.CountablePresentation
public import ANNSUedaBridge.NonseparatedLine

/-! # ANNS IV.3.3. Equality of the formal kernel with the closure of zero in degree one. -/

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

open Functions
open Panels ANNS.ChapterII.OrderedCech Homogeneous
open scoped Panels Functions
namespace Dilation
variable (d : Dilation C) {J : Type} {Ω : Set X}
variable {D : Panels C} {A : Cover C J Ω} (S : D.Selection A)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem zero_of_jet (u : D.cycles) (h : D.toJet n u = 0) :
    (d.shrink D).toGerm (d.component u n) = 0 := by
  let B := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  obtain ⟨T,ht⟩ := (D.kernel_iff B hc (Center.no_interior hr) n u).mp h
  exact d.zero_of_solution T u ht

/-- A class annihilated by every jet map is a limit of zero.
There is no assertion that the sum of the chosen primitives converges. -/
theorem dense_boundaries (u : D.cycles) (h : D.toGerm u ∈ Kfor C) :
    (d.refines D).pull u ∈ closure ((d.shrink D).toGerm.ker : Set (d.shrink D).cycles) := by
  refine mem_closure_of_tendsto (d.expansion u) (Eventually.of_forall fun s => ?_)
  change (d.shrink D).toGerm (∑ n ∈ s,d.component u n) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun n _ => d.zero_of_jet hr hc u ((mem_Kfor _).mp h n))

include d in
theorem proposition_3_3 :
    let _ := Families.natural C
    (Kfor C : Set (convergent C).HOne) = closure ({0} : Set (convergent C).HOne) := by
  let _ := Families.natural C
  refine Subset.antisymm ?_ (Families.formula_285 (id : Panels C → Panels C) hr hc)
  intro x hx
  obtain ⟨E,u,rfl⟩ := Families.generates_all hc x
  change E.toGerm u ∈ _
  rw [← (d.refines E).pull_class]
  have ht : Continuous (d.shrink E).toGerm :=
    Families.continuous_map (id : Panels C → Panels C) (d.shrink E)
  exact (MapsTo.closure (f := (d.shrink E).toGerm)
    (s := ((d.shrink E).toGerm.ker : Set (d.shrink E).cycles)) (t := {0})
    (fun _ h => h) ht) (d.dense_boundaries hr hc u hx)

end Dilation
end
end ANNS.ChapterIV.JetTopology
