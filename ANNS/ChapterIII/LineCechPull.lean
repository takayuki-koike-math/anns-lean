module

public import ANNS.ChapterIII.NowhereZeroUnits

/-! # ANNS III.2.25. Reading the Picard cocycle after refining the native cover -/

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

variable (L : Object A 1)

abbrev nativeCover (L : Object A 1) : L.data.I → Opens X := L.data.U

abbrev ChangeIndex (L : Object A 1) (U : ι → Opens X) := Refinement (nativeCover L) U

def pulled (r : ChangeIndex L U) : Comparison.A A.units U 1 :=
  OrderedCech.pull A.units.obj r 1 L.data.frames.line.atlas.a

theorem pulled_closed (r : ChangeIndex L U) : d A.units U 1 (pulled L r) = 0 := by
  have he : d A.units (nativeCover L) 1 L.data.frames.line.atlas.a = 0 :=
    L.data.frames.line.atlas.closed
  rw [pulled,d_pull,he,map_zero]

theorem pulled_cech (r : ChangeIndex L U) (hu : iSup U = ⊤) :
    cechIso A (bundleClass L) =
      leg A.units.obj 1 hu (Comparison.cl _ (pulled_closed L r)) := by
  refine (cech_apply L).trans ?_
  rw [Descent.Atlas.cech,← leg_apply A.units 1 L.data.frames.line.atlas.total hu r,
    cl_pull]
  rfl

abbrev readUnit {U : Opens X} (s : S A.units.obj U) (x : U) : ℂ :=
  (A.unitsEquiv U s).toMul.val.val x

theorem readUnit_ext {T : Opens X} {s t : S A.units.obj T}
    (h : ∀ x : T, readUnit (A := A) s x = readUnit (A := A) t x) : s = t := by
  apply (A.unitsEquiv T).injective
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Subtype.ext (funext h)

theorem pulled_value (r : ChangeIndex L U) (i j : ι) (x : meet U ![i,j]) :
    readUnit (A := A) (pulled L r ![i,j]) x =
      (L.data.transition (r.index i) (r.index j) x.val).val 0 0 := by
  let T := meet U ![i,j]
  have hi : T ≤ U i := fun _ hx ↦ hx 0
  have hj : T ≤ U j := fun _ hx ↦ hx 1
  have e := edge_pull A.units.obj r L.data.frames.line.atlas.a i j hi hj
  unfold edge part at e
  rw [res_id] at e
  refine (congrArg (fun s ↦ readUnit (A := A) s x) e).trans ?_
  exact cech_transition L _ _ (hi.trans (r.le i)) (hj.trans (r.le j)) x

end HolBundle.Line

end ANNS.ChapterIII.ComplexGeometry
