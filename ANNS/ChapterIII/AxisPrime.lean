module

public import ANNS.ChapterIII.AxesModel

/-! # ANNS III.2.31(iii). The prime ideals of the branches from Oka's coordinate kernel -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace Node

open Atlas


open Oka.Grauert.Coordinate

abbrev center : LocalRing A.object (0 : H 2) ≃+* Oka.HolGerm (H 2) :=
  EuclideanGerm.equivalence (A := A) (fun _ ↦ plain_iff)

theorem center_parameter (i : Fin 2) : center (parameter 0 i) = variableAt i :=
  EuclideanGerm.equivalence_germ (A := A) (fun _ ↦ plain_iff) trivial (coord i)
    (fun z ↦ z i) (analytic_coord i 0) (fun _ ↦ rfl)

abbrev branch (i : Fin 2) : Ideal (LocalRing A.object (0 : H 2)) := Ideal.span {parameter 0 i}

def project (i : Fin 2) : LocalRing A.object (0 : H 2) →+* Oka.HolGerm (H 2) :=
  (evaluate [i]).comp center.toRingHom

theorem coordinate_single (i : Fin 2) : ideal [i] = Ideal.span {variableAt i} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    exact Ideal.subset_span (List.mem_singleton.mp hk ▸ mem_singleton _)
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (variable_mem (List.mem_singleton_self i)))

theorem branch_kernel (i : Fin 2) : RingHom.ker (project i) = branch i := by
  refine Ideal.ext fun a ↦ ?_
  change evaluate [i] (center a) = 0 ↔ _
  rw [← Oka.Grauert.Coordinate.mem_iff,coordinate_single,branch,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
    ← center_parameter, map_dvd_iff]

theorem prime (i : Fin 2) : (branch i).IsPrime :=
  branch_kernel i ▸ RingHom.ker_isPrime (project i)

theorem other {i j : Fin 2} (h : i ≠ j) : parameter 0 i ∉ branch j := by
  rw [← branch_kernel,RingHom.mem_ker]
  change evaluate [j] (center (parameter 0 i)) ≠ 0
  rw [center_parameter,evaluate_variable,ite_eq_right (by simpa using h)]
  exact variable_ne_zero i

end Node

end ANNS.ChapterIII.ComplexGeometry
