module

public import ANNS.ChapterII.RingedCategory

/-! # II.3.95. Values and their preservation for abstract complex locally ringed spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

namespace LocRingSpC

variable (X : LocRingSpC)

def residueEquiv (x : X.space) : ℂ ≃+* X.space.residueField x :=
  RingEquiv.ofBijective ((X.space.Γevaluation x).hom.comp X.scalar)
    ⟨RingHom.injective _, X.residue_surj x⟩

def germValue (x : X.space) : X.space.presheaf.stalk x →+* ℂ :=
  (X.residueEquiv x).symm.toRingHom.comp (X.space.residue x).hom

def value {U : Opens X.space} (x : U) : Sections X.space U →+* ℂ :=
  (X.residueEquiv x).symm.toRingHom.comp (X.space.evaluation x).hom

theorem germValue_eq_zero (x : X.space) (z : X.space.presheaf.stalk x) :
    X.germValue x z = 0 ↔ z ∈ IsLocalRing.maximalIdeal (X.space.presheaf.stalk x) := by
  change (X.residueEquiv x).symm (X.space.residue x z) = 0 ↔ _
  rw [map_eq_zero_iff _ (X.residueEquiv x).symm.injective,remark_3_91]

theorem value_eq_zero {U : Opens X.space} (x : U) (s : Sections X.space U) :
    X.value x s = 0 ↔ X.space.presheaf.germ U x.val x.property s ∈
        IsLocalRing.maximalIdeal (X.space.presheaf.stalk x.val) :=
  X.germValue_eq_zero x.val _

theorem value_const {U : Opens X.space} (x : U) (z : ℂ) :
    X.value x (constants X.space X.scalar U z) = z := by
  apply (X.residueEquiv x).injective
  refine ((X.residueEquiv x).apply_symm_apply _).trans ?_
  exact congrArg (X.space.residue x) (X.space.presheaf.germ_res_apply
    (homOfLE (le_top : U ≤ ⊤)) x.val x.property (X.scalar z))

theorem value_surjective {U : Opens X.space} (x : U) : Function.Surjective (X.value x) :=
  fun z ↦ ⟨_, X.value_const x z⟩

variable {X} {Y : LocRingSpC} (f : X ⟶ Y)

theorem residue_scalar (x : X.space) (z : ℂ) :
    LocallyRingedSpace.residueFieldMap f.val x (Y.residueEquiv (f.val.base x) z) =
      X.residueEquiv x z :=
  (LocallyRingedSpace.Γevaluation_naturality_apply f.val x (Y.scalar z)).trans
    (congrArg (X.space.Γevaluation x) (f.property z))

theorem residue_identity (x : X.space) (a : Y.space.residueField (f.val.base x)) :
    (X.residueEquiv x).symm (LocallyRingedSpace.residueFieldMap f.val x a) =
      (Y.residueEquiv (f.val.base x)).symm a := by
  obtain ⟨z,rfl⟩ := (Y.residueEquiv (f.val.base x)).surjective a
  rw [residue_scalar,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]

theorem remark_3_95 {V : Opens Y.space} (x : (Opens.map f.val.base).obj V)
    (s : Sections Y.space V) :
    X.value x (f.val.c.app (op V) s) = Y.value (U := V) ⟨f.val.base x,x.property⟩ s := by
  exact (congrArg (X.residueEquiv x.val).symm
    (LocallyRingedSpace.evaluation_naturality_apply f.val x s).symm).trans
      (residue_identity f x.val _)

end LocRingSpC
end ANNS.ChapterII.Ringed
