module

public import ANNS.ChapterIII.ThickLineDimension
public import ANNS.ChapterIII.NonzeroIdeal
public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS III.2.49. The surviving nilpotent at each point of a thickened line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

namespace ThickLine

open Node

theorem parameter_ne (p : H 2) (hp : p ∈ axis 1) : parameter p 1 ≠ 0 := by
  let q : (B 1).base := ⟨p,(axis_support 1).ge hp⟩
  have h : localDim (B 1).object q < localDim A.object p := by
    have hm : ModeledAt A.object p 2 := A.pure_iff.mpr (Atlas.plain_pure 2) p
    rw [Dimension.smooth (axis_pure 1 q),Dimension.smooth hm]
    norm_num
  intro he
  apply nonzero_ideal (B 1) q h
  change (B 1).atPoint p = ⊥
  rw [axis_ideal,he,Ideal.span_singleton_eq_bot.mpr rfl]

def w (k : ℕ) (p : (power k).base) : LocalRing (power k).object p :=
  (power k).germRestrict p (parameter p.val 1)

theorem w_pow (k : ℕ) (p : (power k).base) : w k p ^ (k+1) = 0 := by
  let a := parameter p.val 1
  refine (map_pow ((power k).germRestrict p) a (k+1)).symm.trans ?_
  change a ^ (k+1) ∈ RingHom.ker ((power k).germRestrict p)
  rw [DefiningIdeal.germRestrict_ker,stalk]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem w_ne (k : ℕ) (p : (power (k+1)).base) : w (k+1) p ≠ 0 := by
  let a := parameter p.val 1
  have hp : p.val ∈ axis 1 := (support (k+1)).le p.property
  have hn : a ≠ 0 := parameter_ne _ hp
  have := Components.domain (A.manifold.chart p.val)
  intro he
  change a ∈ RingHom.ker ((power (k+1)).germRestrict p) at he
  rw [DefiningIdeal.germRestrict_ker,stalk,Ideal.mem_span_singleton] at he
  obtain ⟨b,hb⟩ := he
  have hu : 1 = a * (a ^ k * b) := mul_left_cancel₀ hn (by
    rw [mul_one,← mul_assoc,← mul_assoc,← pow_two,← pow_add,add_comm 2]
    exact hb)
  have hv : ¬ IsUnit a := (A.object.germValue_eq_zero p.val a).mp
    ((parameter_value p.val 1).trans hp)
  exact hv (isUnit_iff_exists_inv.mpr ⟨_,hu.symm⟩)

theorem singular (k : ℕ) (p : (power (k+1)).base) :
    SingularAt (power (k+1)).object p := by
  intro hm
  have := Components.domain hm
  exact w_ne k p (eq_zero_of_pow_eq_zero (w_pow _ p))

end ThickLine

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
