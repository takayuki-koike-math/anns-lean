module

public import ANNS.ChapterIII.OpenGermInjection

/-! # ANNS III.2.68. The endomorphism of the local ring at a fixed point and invariance of pulled-back germs -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Puncture

open Dimension
open scoped ENat

open Cartier.Pullback

def move {x y : R.space} (h : x = y) : LocalRing R x ≃+* LocalRing R y := by
  cases h
  exact RingEquiv.refl _

def based {φ : R ⟶ R} (e : φ.val.base x = x) : LocalRing R x →+* LocalRing R x :=
  (sharp φ x).comp (move (R := R) e.symm).toRingHom

theorem move_germ {x y : R.space} (h : x = y) (hx : x ∈ U) (s : Sections R.space U) :
    move (R := R) h (germAt R hx s) = germAt R (show y ∈ U from h ▸ hx) s := by
  subst y
  rfl

theorem sharp_germ {φ : T ⟶ R} (y : T.space) (hx : φ.val.base y ∈ U)
    (s : Sections R.space U) :
    sharp φ y (germAt R hx s) =
      germAt T (show y ∈ pre φ U from hx) (φ.val.c.app (op U) s) :=
  PresheafedSpace.stalkMap_germ_apply φ.val.toHom U y hx s

theorem based_germ {φ : R ⟶ R} (e : φ.val.base x = x) (hx : x ∈ U)
    (s : Sections R.space U) :
    based e (germAt R hx s) =
      germAt R (show x ∈ pre φ U from show φ.val.base x ∈ U from e.symm ▸ hx)
        (φ.val.c.app (op U) s) := by
  change sharp φ x (move (R := R) e.symm _) = _
  rw [move_germ,sharp_germ]

theorem move_residue {x y : R.space} (h : x = y) (a : LocalRing R x) :
    R.germValue y (move (R := R) h a) = R.germValue x a := by
  subst y
  rfl

theorem sharp_residue (φ : T ⟶ R) (y : T.space) (a : LocalRing R (φ.val.base y)) :
    T.germValue y (sharp φ y a) = R.germValue (φ.val.base y) a :=
  (congrArg (T.residueEquiv y).symm (ConcreteCategory.congr_hom
    (LocallyRingedSpace.residue_comp_residueFieldMap_eq_stalkMap_comp_residue φ.val y) a).symm).trans
      (LocRingSpC.residue_identity φ y (R.space.residue (φ.val.base y) a))

theorem based_residue {φ : R ⟶ R} (e : φ.val.base x = x) (a : LocalRing R x) :
    R.germValue x (based e a) = R.germValue x a :=
  (sharp_residue φ x (move (R := R) e.symm a)).trans (move_residue e.symm a)

theorem invariant {α : T ⟶ T} {y : T.space} (e : α.val.base y = y)
    (φ : T ⟶ R) (hc : α ≫ φ = φ) (a : LocalRing R (φ.val.base y)) :
    based e (sharp φ y a) = sharp φ y a := by
  obtain ⟨U,hu,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  change based e (sharp φ y (germAt R hu s)) = sharp φ y (germAt R hu s)
  rw [sharp_germ,based_germ]
  have aux (g : T ⟶ R) (eg : g = φ) (hg : g.val.base y ∈ U) :
      germAt T (show y ∈ pre g U from hg) (g.val.c.app (op U) s) =
      germAt T (show y ∈ pre φ U from hu) (φ.val.c.app (op U) s) := by
    subst g
    rfl
  exact aux (α ≫ φ) hc (show φ.val.base (α.val.base y) ∈ U from e.symm ▸ hu)

end Puncture

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
