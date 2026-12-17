module

public import ANNS.ChapterIII.TrivializingFunctions

/-! # ANNS III.2.25. A closed logarithm cochain forces integral Chern class zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

variable [T2Space X] [ParacompactSpace X]

theorem zero_of_logs {U : ι → Opens X} (hu : iSup U = ⊤) (a : A (units X) U 1)
    (ha : d (units X) U 1 a = 0) (l : A (scalars X) U 1)
    (hl : d (scalars X) U 1 l = 0) (he : cm U (exponential X) 1 l = a) :
    firstChern hu a ha = 0 := by
  obtain ⟨b,hb,hm,hk⟩ := firstChern_log hu a ha l he
  rw [hl] at hm
  have hz : b = 0 := by
    funext t
    apply Subtype.ext
    funext x
    apply Int.cast_injective (α := ℂ)
    change ((b t).val x : ℂ) = ((0:ℤ) : ℂ)
    rw [Int.cast_zero]
    exact congrArg (fun z : (continuousValues X ℂ).group (meet U t) ↦ z.val x) (congrFun hm t)
  have hc : cl b hb = 0 := (cl_zero_iff b hb).mpr ⟨0,(map_zero _).trans hz.symm⟩
  rw [← hk,hc,map_zero]

end LineDegree

end ANNS.ChapterIII.ComplexGeometry
