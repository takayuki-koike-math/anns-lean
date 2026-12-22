module

public import ANNSUedaBridge.PatchPrimitive
public import ANNSUedaBridge.LogarithmicExact

/-! # ANNS IV.1.40. The ambient inverse image and the reduced sheaf agree on open subsets in degree one. -/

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

namespace Panels

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem ideal_zero_of_open (ho : IsOpen C) (hx : x ∈ C) (t : Stalk x)
    (h : t ∈ ideal C x) : t = 0 := by
  obtain ⟨g,hg,_⟩ := t.property
  have hv := (mem_centerStalkIdeal_representative 𝓘(ℂ,ℂ × ℂ) C x t g hg).mp h
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at hv
  apply Subtype.ext
  rw [← hg]
  apply Filter.Germ.coe_eq.mpr
  rwa [nhdsSet_singleton]

theorem include_zero_open (ho : IsOpen C) (y : (power C 0).HOne) :
    includeH C 0 y = 0 := by
  obtain ⟨I,T,c,rfl⟩ := Cycle.represents y
  let d : Cycle (convergent C) T :=
    ⟨c.total,c.val,fun i j => (c.regular i j).1,c.add⟩
  have h : includeH C 0 c.cohomology = d.cohomology :=
    Coeff.inclusion_class (forget_power 0) c d (fun _ _ _ _ _ => rfl)
  rw [h,d.zero_iff_glues]
  refine ⟨fun _ => 0,fun i j p hi hj => ?_⟩
  have ht : c.val i j p hi hj ∈ ideal C p.val ^ (0+1) := (c.regular i j).2 ⟨p,hi,hj⟩
  have hz : c.val i j p hi hj = 0 := ideal_zero_of_open ho p.property _ (by
    rw [zero_add,pow_one] at ht
    exact ht)
  change (0 : Stalk p.val) = c.val i j p hi hj + 0
  rw [hz,add_zero]

theorem acyclic_of_reduced (h : ∀ x : (jets (U : Set X) 0).HOne,x = 0) :
    AcyclicOne U := by
  intro x
  obtain ⟨y,rfl⟩ := (restriction_zero (n := 0) x).mp (h _)
  exact include_zero_open U.isOpen y

end Panels

end
end ANNS.ChapterIV.JetTopology
