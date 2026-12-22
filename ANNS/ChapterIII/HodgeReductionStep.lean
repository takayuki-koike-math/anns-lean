module

public import ANNS.ChapterIII.FlatDeRhamGroup
public import ANNS.ChapterIII.HodgeFirstType

/-! # ANNS III.2.126. Removing one bidegree by a harmonic representative and a genuine exact term -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

theorem boundaries_closed : boundaries u k ≤ cycles u k := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨?_,u.d_square ⊤ a⟩
  cases k with
  | zero =>
    have e : a = 0 := (Submodule.mem_bot ℂ).mp ha
    rw [e,map_zero]
    exact Submodule.zero_mem _
  | succ k => exact total_differential u.metric ha

variable [T2Space X] [CompactSpace X]

theorem harmonic_closed :
    totalHarmonic g u.metric k ≤ cycles u k := by
  intro v hv
  exact ⟨hv.1,((total_kernel g u.metric v).mp hv.2).1⟩

theorem reduce_step (hg : g.Kahler) (hl : l ≤ k) {v : P.MixedForm ⊤}
    (hv : v ∈ step P k l) (hc : u.metric.connection.D ⊤ v = 0) :
    ∃ z d w : P.MixedForm ⊤, z ∈ totalHarmonic g u.metric k ∧
      d ∈ boundaries u k ∧ w ∈ step P k (l+1) ∧
      u.metric.connection.D ⊤ w = 0 ∧ v = z + d + w := by
  obtain ⟨y,t,hy,ht,rfl⟩ := first_type hv
  have h0 := first_closed u.metric hy ht hc
  obtain ⟨z,a,hz,hz',ha,ha',e⟩ := closed_anti_split g u.metric hy h0
  have hm : z ∈ totalHarmonic g u.metric k :=
    ⟨total_of_type hz' (Nat.add_sub_of_le hl),(total_zero_iff g u hg z).mpr hz⟩
  have hb : u.metric.connection.D ⊤ a ∈ boundaries u k :=
    ⟨a,source_type (q := k-l) ha (Nat.add_sub_of_le hl) ha',rfl⟩
  have he : y+t = z + u.metric.connection.D ⊤ a + (t - hol u.metric ⊤ a) := by
    rw [e,mixed_decomposition,LinearMap.add_apply]
    abel
  refine ⟨z,_,_,hm,hb,Submodule.sub_mem _ ht ?_,?_,he⟩
  · by_cases h : k-l = 0
    · rw [ha' h,map_zero]
      exact Submodule.zero_mem _
    exact step_mem (hol_type u.metric ha) (by omega) le_rfl
  · have hd := (killed_by_all g u hg hz).2.2.2.2.1
    rwa [he,map_add,map_add,hd,u.d_square,zero_add,zero_add] at hc

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
