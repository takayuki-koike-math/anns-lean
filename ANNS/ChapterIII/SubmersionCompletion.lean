module

public import ANNS.ChapterIII.SliceCoordinates

/-! # ANNS III.2.7. Completing the defining differentials to coordinates -/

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

open Module

theorem complete_rows (L : H n →L[ℂ] H r) (hs : Function.Surjective L) :
    ∃ m, n = m+r ∧ ∃ P : H n →L[ℂ] H m, Function.Bijective (P.prod L) := by
  let K := LinearMap.ker L.toLinearMap
  let m := finrank ℂ K
  have hk : n = m+r := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
    simpa only [H,finrank_pi,Fintype.card_fin,add_comm] using h.symm
  let e : K ≃L[ℂ] H m := ContinuousLinearEquiv.ofFinrankEq (by simp [H,m])
  obtain ⟨q,hq⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let P := e.toContinuousLinearMap.comp q.toContinuousLinearMap
  have he (z : K) : P z.val = e z := congrArg e (DFunLike.congr_fun hq z)
  have hi : Function.Injective (P.prod L) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    have h₁ : P z = 0 := congrArg Prod.fst hz
    have h₂ : L z = 0 := congrArg Prod.snd hz
    let w : K := ⟨z,h₂⟩
    have ht : w = 0 := e.injective (by rw [← he,h₁,map_zero])
    exact congrArg Subtype.val ht
  have hdim : finrank ℂ (H n) = finrank ℂ (H m × H r) := by
    simp [H,finrank_prod,hk]
  exact ⟨m,hk,P,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P.prod L).toLinearMap) hdim).mp hi⟩

end Slice

end ANNS.ChapterIII.ComplexGeometry
