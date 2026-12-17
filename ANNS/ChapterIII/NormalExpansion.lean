module

public import ANNS.ChapterIII.NormalIdeal
public import Oka.NullDivision

/-! # ANNS Mini-Exercise III.2.8(i). Local coefficients, including points off the slice -/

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

theorem germ_last (hz : last m r z = 0) (i : Fin r) :
    germAt (fun y : H (m+r) ↦ last m r y i) z (analytic_coord (Fin.natAdd m i) z) =
      normalVar m r i := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall (fun y ↦ ?_)
  change last m r (y+z) i = last m r y i
  rw [map_add,hz,add_zero]

theorem normal_expansion (hf : AnalyticAt ℂ f z)
    (hv : ∀ᶠ y in 𝓝 z, last m r y = 0 → f y = 0) :
    ∃ c : Fin r → H (m+r) → ℂ, (∀ i, AnalyticAt ℂ (c i) z) ∧
      ∀ᶠ y in 𝓝 z, f y = ∑ i, c i y * last m r y i := by
  let g (i : Fin r) (y : H (m+r)) := last m r y i
  have hg (i : Fin r) : AnalyticAt ℂ (g i) z := analytic_coord (Fin.natAdd m i) z
  apply (Oka.Nullstellensatz.combination g hg hf).mp
  change germAt f z hf ∈ Ideal.span (Set.range fun i ↦ germAt (g i) z (hg i))
  by_cases hz : last m r z = 0
  · rw [show (fun i ↦ germAt (g i) z (hg i)) = normalVar m r from funext (germ_last hz)]
    exact normal_mem hf hz hv
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have hu : IsUnit (germAt (g i) z (hg i)) := by
      rw [isUnit_iff_value_ne_zero,germAt_value]
      exact hi
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) hu]
    trivial

end Slice

end ANNS.ChapterIII.ComplexGeometry
