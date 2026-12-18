module

public import ANNS.ChapterIII.HolomorphicUnitImage

/-! # ANNS III.2.64. Equality at one total quotient ring gives equality on a smaller open neighbourhood -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

theorem local_zero (f : M R U) (hx : x ∈ U)
    (he : atPoint R (U := U) ⟨x,hx⟩ f = 0) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U), res i f = 0 := by
  obtain ⟨V,hv,i,a,b,hb,hf⟩ := local_rep f ⟨x,hx⟩
  have ha : germAt R hv a = germAt R hv 0 := by
    apply injective _
    have eq := hf ⟨x,hv⟩
    change atPoint R (U := U) ⟨x,hx⟩ f * _ = embed _ (germAt R hv a) at eq
    rw [he,zero_mul] at eq
    rw [map_zero,map_zero,← eq]
  obtain ⟨W,j,_,hw,ha'⟩ := equal_near _ _ hv hv ha
  rw [map_zero] at ha'
  refine ⟨W,hw,j.trans i,ext fun p ↦ ?_⟩
  have hu : IsUnit (imageAt R (U := V) ⟨_,j p.property⟩ b) :=
    invertible_iff.mpr (hb ⟨_,j p.property⟩)
  apply hu.mul_left_inj.mp
  rw [map_zero,zero_mul,atPoint_res]
  exact (hf ⟨_,j p.property⟩).trans (by rw [← image_cut j a p,ha',map_zero])

theorem local_eq (f : M R U) (g : M R V) (hu : x ∈ U) (hv : x ∈ V)
    (he : atPoint R (U := U) ⟨x,hu⟩ f = atPoint R (U := V) ⟨x,hv⟩ g) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), res i f = res j g := by
  let D := U ⊓ V
  have e : atPoint R (U := D) ⟨x,hu,hv⟩
      (res inf_le_left f - res inf_le_right g) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
  obtain ⟨W,hw,k,hk⟩ := local_zero _ _ e
  rw [map_sub] at hk
  exact ⟨W,hw,k.trans inf_le_left,k.trans inf_le_right,sub_eq_zero.mp hk⟩

theorem local_unit_eq (f : (M R U)ˣ) (g : (M R V)ˣ) (hu : x ∈ U) (hv : x ∈ V)
    (he : atUnit R (U := U) ⟨x,hu⟩ f = atUnit R (U := V) ⟨x,hv⟩ g) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V),
      resUnit i f = resUnit j g := by
  obtain ⟨W,hw,i,j,hj⟩ := local_eq f.val g.val hu hv (congrArg Units.val he)
  exact ⟨W,hw,i,j,Units.ext hj⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
