module

public import ANNS.ChapterIII.NewCoordinates

/-! # ANNS III.2.7, (141). The ordered coordinate subspace in any codimension -/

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

def blocks (m r : ℕ) : H (m+r) ≃L[ℂ] (H m × H r) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z ↦ (fun j ↦ z (j.castAdd r),fun j ↦ z (Fin.natAdd m j))
    invFun := fun z ↦ Fin.append z.1 z.2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := by
      intro z
      funext j
      refine Fin.addCases ?_ ?_ j <;> intro i <;> simp
    right_inv := by
      intro z
      exact Prod.ext (funext fun _ ↦ Fin.append_left ..) (funext fun _ ↦ Fin.append_right ..) }

def first (m r : ℕ) : H (m+r) →L[ℂ] H m :=
  (ContinuousLinearMap.fst ℂ (H m) (H r)).comp (blocks m r).toContinuousLinearMap

def last (m r : ℕ) : H (m+r) →L[ℂ] H r :=
  (ContinuousLinearMap.snd ℂ (H m) (H r)).comp (blocks m r).toContinuousLinearMap

def incl (m r : ℕ) : H m →L[ℂ] H (m+r) :=
  (blocks m r).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (H m) (H r))

theorem incl_apply (v : H m) : incl m r v = Fin.append v 0 := rfl

theorem first_apply (z : H (m+r)) (i : Fin m) :
    first m r z i = z (i.castAdd r) := rfl

theorem last_apply (z : H (m+r)) (i : Fin r) :
    last m r z i = z (Fin.natAdd m i) := rfl

@[simp] theorem first_incl (v : H m) : first m r (incl m r v) = v :=
  congrArg Prod.fst ((blocks m r).apply_symm_apply (v,0))

@[simp] theorem last_incl (v : H m) : last m r (incl m r v) = 0 :=
  congrArg Prod.snd ((blocks m r).apply_symm_apply (v,0))

theorem incl_first {z : H (m+r)} (hz : last m r z = 0) :
    incl m r (first m r z) = z := by
  change (blocks m r).symm (first m r z,0) = z
  rw [← hz]
  exact (blocks m r).symm_apply_apply z

theorem injective (m r : ℕ) : Function.Injective (incl m r) :=
  Function.LeftInverse.injective first_incl

theorem surjective (m r : ℕ) : Function.Surjective (last m r) :=
  fun w ↦ ⟨(blocks m r).symm (0,w),congrArg Prod.snd ((blocks m r).apply_symm_apply _)⟩

theorem range (m r : ℕ) : Set.range (incl m r) = {z | last m r z = 0} := by
  ext z
  exact ⟨by rintro ⟨v,rfl⟩; exact last_incl _,fun hz ↦ ⟨_,incl_first hz⟩⟩

end Slice

end ANNS.ChapterIII.ComplexGeometry
