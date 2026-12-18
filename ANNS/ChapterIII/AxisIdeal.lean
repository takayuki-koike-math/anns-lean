module

public import ANNS.ChapterIII.AxisFrame

/-! # ANNS III.2.31(iii). Identifying the chart generators of the vanishing ideal with the coordinate -/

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

namespace Node

open Atlas


abbrev B (i : Fin 2) := A.vanishing (axis i)

theorem axis_support (i : Fin 2) : (B i).support = axis i :=
  vanishing_support (smooth i).analytic

theorem frame_equation (i : Fin 2) (p : axis i) (k : Fin 1) :
    (axisFrame i p).equation k =
      A.object.space.presheaf.map (homOfLE (le_top : (axisFrame i p).domain ≤ ⊤)).op (coord i) := by
  rw [Subsingleton.elim k 0]
  apply Subtype.ext
  funext z
  change z.val (Equiv.swap 1 i 1) - p.val (Equiv.swap 1 i 1) = z.val i
  rw [Equiv.swap_apply_left,show p.val i = 0 from p.property,sub_zero]

theorem parameter_unit (i : Fin 2) (p : H 2) (h : p i ≠ 0) : IsUnit (parameter p i) := by
  exact of_not_not fun he ↦ h ((parameter_value p i).symm.trans
    ((A.object.germValue_eq_zero p _).mpr he))

theorem axis_ideal (i : Fin 2) (p : H 2) :
    (B i).atPoint p = Ideal.span {parameter p i} := by
  by_cases hp : p ∈ axis i
  · let q : axis i := ⟨p,hp⟩
    let a := axisFrame i q
    have e : (B i).atPoint p =
        Ideal.span (Set.range fun j : Fin 1 ↦
          A.object.space.presheaf.germ a.domain p a.mem (a.equation j)) :=
      (B i).atPoint_span a.generator a.spans a.mem
    have he : (fun j : Fin 1 ↦ A.object.space.presheaf.germ a.domain p a.mem (a.equation j)) =
        fun _ ↦ parameter p i := by
      funext j
      rw [frame_equation i q j]
      exact A.object.space.presheaf.germ_res_apply (homOfLE (le_top : a.domain ≤ ⊤)) p a.mem (coord i)
    rw [e,he,Set.range_const]
  rw [(B i).off_support ((axis_support i).symm ▸ hp),Ideal.span_singleton_eq_top.mpr
    (parameter_unit i p hp)]

end Node

end ANNS.ChapterIII.ComplexGeometry
