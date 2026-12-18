module

public import ANNS.ChapterIII.HypersurfaceDimension
public import ANNS.ChapterIII.IsolatedDimension
public import ANNS.ChapterIII.NodeComponents

/-! # ANNS III.2.41. Dimension of the thick point and of the reduced cross at its singular point -/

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

namespace Dimension

open Branches
open scoped ENat

open Atlas

theorem thick_pure (k : ℕ) : Pure (DoublePoint.power k).object 0 := by
  refine ⟨⟨DoublePoint.origin k⟩,fun p ↦ ?_⟩
  rw [Nat.cast_zero,zero_iff_isolated (DoublePoint.complexSpace k)]
  have e : ({p} : Set (DoublePoint.power k).object.space) = Set.univ :=
    Set.eq_univ_of_forall fun q ↦ (DoublePoint.unique k q).trans (DoublePoint.unique k p).symm
  rw [e]
  exact isOpen_univ

open Node

theorem node_center : localDim J.object origin = 1 := by
  have hm : ModeledAt A.object (0 : H 2) 2 :=
    (A.pure_iff.mpr (plain_pure 2)) _
  have hd := (corollary_2_5 A.manifold).2 (0 : H 2) |>.2.1
  let a := parameter (0 : H 2) 0 * parameter (0 : H 2) 1
  have nz (i : Fin 2) : parameter (0 : H 2) i ≠ 0 := by
    intro he
    apply part_ne i
    change J.germRestrict origin (parameter (0 : H 2) i) = 0
    rw [he,map_zero]
  have ha : a ≠ 0 := mul_ne_zero (nz 0) (nz 1)
  have hv : A.object.germValue (0 : H 2) a = 0 := by
    simp only [a,map_mul,parameter_value,Pi.zero_apply]
    exact zero_mul (0 : ℂ)
  have e : localDim J.object origin + 1 = (2:ℕ) := by
    refine Eq.trans (congrArg (· + (1:Value))
      (ringKrullDim_eq_of_ringEquiv (J.stalkQuotient origin)).symm) ?_
    change ringKrullDim (LocalRing A.object (0 : H 2) ⧸ J.atPoint (0 : H 2)) + 1 = _
    rw [node_ideal]
    exact hypersurface hm a ha hv
  obtain ⟨k,hk⟩ := local_finite space origin
  rw [hk] at e ⊢
  have h : k+1 = 2 := by exact_mod_cast e
  rw [show k = 1 by omega,Nat.cast_one]

theorem node_pure : Pure J.object 1 := by
  refine ⟨⟨origin⟩,fun p ↦ ?_⟩
  by_cases h : p = origin
  · rw [h,Nat.cast_one]
    exact node_center
  exact smooth (away p h)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
