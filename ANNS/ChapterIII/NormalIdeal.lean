module

public import ANNS.ChapterIII.SliceCoordinates
public import Oka.CoordinateKernel

/-! # ANNS Mini-Exercise III.2.8(i), Appendix p.898. The exact ideal of the normal variables -/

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

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

open Oka Oka.HolGerm Oka.Grauert.Coordinate

variable {z : H (m+r)} {f : H (m+r) → ℂ}

def normalList (m r : ℕ) := (Finset.univ : Finset (Fin r)).toList.map (Fin.natAdd m)

theorem project_last (z : H (m+r)) : last m r (project (normalList m r) z) = 0 := by
  funext i
  have hi : Fin.natAdd m i ∈ normalList m r := List.mem_map_of_mem
    (Finset.mem_toList.mpr (Finset.mem_univ i))
  rw [last_apply,project,ite_eq_left hi]
  rfl

def normalVar (m r : ℕ) (j : Fin r) : HolGerm (H (m+r)) := variableAt (Fin.natAdd m j)

theorem normal_span (m r : ℕ) :
    Ideal.span (Set.range (normalVar m r)) = RingHom.ker (evaluate (normalList m r)) := by
  rw [Oka.Grauert.Coordinate.kernel]
  apply congrArg Ideal.span
  ext t
  change (∃ i : Fin r, normalVar m r i = t) ↔ t ∈ (normalList m r).map variableAt
  rw [normalList,List.map_map,List.mem_map]
  simp only [Finset.mem_toList,Finset.mem_univ,true_and]
  rfl

theorem normal_mem (hf : AnalyticAt ℂ f z) (hz : last m r z = 0)
    (hv : ∀ᶠ y in 𝓝 z, last m r y = 0 → f y = 0) :
    germAt f z hf ∈ Ideal.span (Set.range (normalVar m r)) := by
  rw [normal_span,RingHom.mem_ker]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ht : Tendsto (fun y ↦ project (normalList m r) y + z) (𝓝 0) (𝓝 z) := by
    simpa only [zero_add] using (project_tendsto (normalList m r)).add
      (tendsto_const_nhds (x := z))
  exact (ht.eventually hv).mono fun y hy ↦ hy (by rw [map_add,project_last,hz,zero_add])

end Slice

end ANNS.ChapterIII.ComplexGeometry
