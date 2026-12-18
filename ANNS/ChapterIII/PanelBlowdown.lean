module

public import ANNS.ChapterIII.LiftedPanels

/-! # ANNS III.2.73. Both substitutions in (144) for a surface, including the exceptional locus. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open ANNS.Projective ProjectiveAtlas Tautological

variable (a : Panel M) [T1Space X]

def fstMap (z : H 2) : H 2 := ![z 0,z 0 * z 1]
def sndMap (z : H 2) : H 2 := ![z 0 * z 1,z 1]

theorem pair_ext {u v : H 2} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  funext j
  fin_cases j
  · exact h₀
  exact h₁

theorem raw_map (i : Fin 2) (z : H 2) :
    a.center.proj ((a.raw i).loc z) =
      a.loc (beta (basis 1) (param (basis 1) (frame (basis 1) i)
        (Slice.first 1 1 z) (Slice.last 1 1 z 0))) :=
  a.center.proj_chart _

theorem first_map (z : H 2) :
    a.center.proj (a.first.loc z) = a.loc (fstMap z) := by
  change a.center.proj ((a.raw 0).loc (flip.symm z)) = _
  rw [a.raw_map]
  apply congrArg a.loc
  have he := formula_144 (basis 1) 0 (Slice.first 1 1 (flip.symm z)) (Slice.last 1 1 (flip.symm z) 0)
  exact pair_ext he.1 (he.2 0)

theorem second_map (z : H 2) :
    a.center.proj (a.second.loc z) = a.loc (sndMap z) := by
  change a.center.proj ((a.raw 1).loc z) = _
  rw [a.raw_map]
  apply congrArg a.loc
  have he := formula_144 (basis 1) 1 (Slice.first 1 1 z) (Slice.last 1 1 z 0)
  exact pair_ext ((he.2 0).trans (mul_comm _ _)) he.1

theorem first_exc (z : H 2) :
    a.center.proj (a.first.loc z) = a.origin ↔ z 0 = 0 := by
  rw [a.first_map,origin,a.inj.eq_iff]
  exact ⟨fun h ↦ congrFun h 0,fun h ↦ pair_ext h (by change z 0 * z 1 = 0; rw [h,zero_mul])⟩

theorem second_exc (z : H 2) :
    a.center.proj (a.second.loc z) = a.origin ↔ z 1 = 0 := by
  rw [a.second_map,origin,a.inj.eq_iff]
  exact ⟨fun h ↦ congrFun h 1,fun h ↦ pair_ext (by change z 0 * z 1 = 0; rw [h,mul_zero]) h⟩

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
