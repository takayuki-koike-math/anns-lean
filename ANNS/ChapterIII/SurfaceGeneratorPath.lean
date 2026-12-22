module

public import ANNS.ChapterIII.SurfaceFundamentalSum

/-! # ANNS III.2.141. Moving the integral generator across a common edge -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

namespace Orientation
variable (o : Orientation U)

def atFace (a : Face U) : Z U := o.sign a • generator o.dim a

theorem local_entry (a t : Face U) :
    evaluate U (o.atFace a).val t = o.sign t * mark a t := by
  change evaluate U (o.sign a • (generator o.dim a).val) t = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,generator_value,mark]
  split
  · subst t
    rfl
  simp

theorem entry (a t : Face U) :
    o.sign t * evaluate U (o.atFace a).val t = mark a t := by
  rw [local_entry,← mul_assoc,square,one_mul]

theorem joined {a b : Face U} (h : Joined o.sign a b) :
    projection U (o.atFace a) = projection U (o.atFace b) := by
  obtain ⟨e,he⟩ := h
  apply project_eq _ _ (edges U (unitEdge e))
  rw [map_sub]
  funext t
  rw [Pi.sub_apply,incidence_eval]
  have hn : o.sign t ≠ 0 := by
    rcases o.unit t with h|h <;> rw [h] <;> decide
  apply mul_left_cancel₀ hn
  rw [mul_sub,entry,entry,he]

theorem same (a b : Face U) : projection U (o.atFace a) = projection U (o.atFace b) := by
  induction o.connected a b with
  | rel a b h => exact o.joined h
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e f => exact e.trans f

variable [Finite ι]

theorem pairing_at (a : Face U) : o.pairing (projection U (o.atFace a)) = 1 := by
  change ∑ t : Face U,o.sign t * evaluate U (o.atFace a).val t = _
  simp [entry,mark]

theorem pairing_surjective : Surjective o.pairing := by
  intro z
  obtain ⟨a⟩ := o.nonempty
  exact ⟨z • projection U (o.atFace a),by rw [map_smul,pairing_at,smul_eq_mul,mul_one]⟩

end Orientation

end ANNS.ChapterIII.SurfaceDegree