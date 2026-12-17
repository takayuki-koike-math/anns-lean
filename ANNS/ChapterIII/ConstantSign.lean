module

public import ANNS.ChapterIII.TwoSetCech

/-! # ANNS III.2.25. Changing just the w-frame by the holomorphic unit −1 -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle.Line

open OrderedCech OrderedCech.Comparison GeometricDescent
open ANNS.ChapterII.Ringed.InternalHom (space)
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {ι : Type} {U : ι → Opens X}

variable (A) (W : Fin 2 → Opens X)

def signChoice : Comparison.A A.units W 0 := fun t ↦
  (Descent.unitSection (space A.functions) (meet W t)).symm
    (if t 0 = 0 then Additive.ofMul (-1) else 0)

theorem sign_edge (x : meet W ![1,0]) :
    readUnit (A := A) (d A.units W 0 (signChoice A W) ![1,0]) x = -1 := by
  let T := meet W ![1,0]
  have h : T ≤ W 1 := fun _ hx ↦ hx 0
  have k : T ≤ W 0 := fun _ hx ↦ hx 1
  have e := delta_zero A.units.obj W (signChoice A W) 1 0 h k
  unfold edge part at e
  rw [res_id] at e
  refine (congrArg (fun s ↦ readUnit (A := A) s x) e).trans ?_
  have he : point A.units.obj W (signChoice A W) 1 h = 0 := by
    unfold point part signChoice
    simp
  rw [he,sub_zero]
  rfl

theorem square_equiv (a b : Comparison.A A.units W 1)
    (ha : d A.units W 1 a = 0) (hb : d A.units W 1 b = 0)
    (he : ∀ x : meet W ![1,0], readUnit (A := A) (a ![1,0]) x =
      - (readUnit (A := A) (b ![1,0]) x)^2) :
    Comparison.cl a ha = Comparison.cl b hb + Comparison.cl b hb := by
  rw [← cl_add]
  apply same_class _ _ _ _ (signChoice A W)
  apply eq_sub_iff_add_eq.mpr
  apply readUnit_ext
  intro x
  change readUnit (A := A) (d A.units W 0 (signChoice A W) ![1,0]) x *
    (readUnit (A := A) (b ![1,0]) x * readUnit (A := A) (b ![1,0]) x) = _
  rw [sign_edge,he,pow_two,neg_one_mul]

end HolBundle.Line

end ANNS.ChapterIII.ComplexGeometry
