module

public import ANNSUedaBridge.NeighborhoodPicTensor

/-! # ANNS IV.6.9, IV.7.3. Picard identities via explicit refinements. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  {C : Set X} {p : X}

namespace AnalyticPicard
namespace Atlas
variable (A B D : Atlas C)

theorem tensor_comm : (A.tensor B).Same (B.tensor A) :=
  same_refine _ _ (fun ij => (ij.2,ij.1)) (fun _ _ h => ⟨h.2,h.1⟩)
    (fun _ _ _ _ => mul_comm _ _)

theorem tensor_assoc : ((A.tensor B).tensor D).Same (A.tensor (B.tensor D)) :=
  same_refine _ _ (fun ij => (ij.1.1,ij.1.2,ij.2))
    (fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ _ _ _ => mul_assoc _ _ _)

theorem trivial_tensor : ((trivial C).tensor A).Same A :=
  same_refine _ _ (fun i => i.2) (fun _ => inter_subset_right) (fun _ _ _ _ => one_mul _)

theorem dual_tensor : (A.dual.tensor A).Same (trivial C) := by
  refine ⟨{ I := A.Index
            V := A.domain
            isOpen := A.line.isOpen
            covers := A.covers
            left := fun i => (i,i)
            right := fun _ => ()
            fst := fun _ _ h => ⟨h,h⟩
            snd := fun _ => subset_univ _
            a := fun _ _ => 1
            hol := fun _ => contMDiffOn_const
            ne := fun _ _ _ => one_ne_zero
            eqn := ?_ }⟩
  intro i j x hx
  change 1 * (1 : ℂ) = (A.line.g i j x)⁻¹ * A.line.g i j x * 1
  rw [inv_mul_cancel₀ (A.line.ne _ _ _ hx)]

theorem trivial_iff : A.Same (trivial C) ↔ A.line.TrivialNear C := by
  constructor
  · rintro ⟨h⟩
    refine Line.Refined.trivial (P := A.line) (K := h.I) {
      V := h.V, isOpen := h.isOpen, covers := h.covers, ι := h.left, sub := h.fst
      a := h.a, hol := h.hol, ne := h.ne, eqn := ?_ }
    intro i j x hx
    exact (mul_one _).symm.trans (h.eqn i j x hx)
  rintro ⟨V,hV,hc,_,⟨u⟩⟩
  refine ⟨{ I := A.Index
            V := fun i => A.domain i ∩ V
            isOpen := fun i => (A.line.isOpen i).inter hV
            covers := ?_
            left := id
            right := fun _ => ()
            fst := fun _ => inter_subset_left
            snd := fun _ => subset_univ _
            a := u.a
            hol := u.hol
            ne := u.ne
            eqn := ?_ }⟩
  · intro x hx
    obtain ⟨i,hi⟩ := A.contains hx
    exact mem_iUnion.mpr ⟨i,hi,hc hx⟩
  intro i j x hx
  exact (mul_one _).trans (u.eqn i j x ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩)

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
