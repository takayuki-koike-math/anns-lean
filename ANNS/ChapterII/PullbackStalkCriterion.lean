module

public import ANNS.ChapterII.PullbackStalkSource
public import ANNS.ChapterII.PullbackStalkRestriction

/-! # ANNS II.3.99 and II.3.107. Equivalence of sheaf flatness, flatness on stalks and exact pullback. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

theorem factor : (coefficient f x).comp (unitPoint f x).hom = sharp f x := by
  ext z
  obtain ⟨V,hv,r,rfl⟩ := Y.presheaf.exists_germ_eq z
  have h := remark_3_93 f
  rw [Adjunction.homEquiv_unit] at h
  change coefficient f x (sharp (unitSharp f) x
    (germR (X := Y) (x := atBase f x) hv r)) =
      sharp f x (germR (X := Y) (x := atBase f x) hv r)
  refine (congrArg (coefficient f x) (sharp_germ (unitSharp f) x (U := V) hv r)).trans
    (Eq.trans ?_ (sharp_germ f x hv r).symm)
  exact (coefficient_germ f x (V := preimage f V) hv ((unitTo f V).hom r)).trans
    (congrArg (germR (X := X) (T := preimage f V) (x := x) hv)
      (congrArg (fun t : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
        X.sheaf ↦ (t.hom.app (op V)).hom r) h))

theorem flatAt_iff : FlatAt f x ↔ (coefficient f x).Flat := by
  change (sharp f x).Flat ↔ _
  rw [← factor]
  exact RingHom.Flat.comp_iff_of_bijective_right
    ((ConcreteCategory.isIso_iff_bijective (unitPoint f x)).mp (unitPoint_iso f x))

theorem asModule_of_flatAt (h : ∀ x : X, FlatAt f x) : Modules.Flat (asModule f) := by
  apply (TensorStalk.flat_iff _).mpr
  intro y
  let := (coefficient f y).toAlgebra
  have : Module.Flat ((sourceRinged f).presheaf.stalk y) (X.presheaf.stalk y) :=
    (flatAt_iff f y).mp (h y)
  exact Module.Flat.of_linearEquiv (moduleEquiv f y)

theorem asModule_iff : Modules.Flat (asModule f) ↔ ∀ x : X, FlatAt f x :=
  ⟨fun h x ↦ flatAt_of_asModule f x h,asModule_of_flatAt f⟩

/-- II.3.107 and the converse, with no hypotheses on the spaces or on the stalk rings. -/
theorem proposition_3_107_iff :
    ExactFunctor (inverse f) ↔ Modules.Flat (asModule f) :=
  (exact_iff f).trans (asModule_iff f).symm

end ANNS.ChapterII.Ringed.PullbackStalk
