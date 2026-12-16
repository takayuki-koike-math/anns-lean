module

public import ANNS.ChapterII.RingedTwistLocal

/-! # II.3.105. Repeated tensor products of a module sheaf with line bundles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

abbrev adj (X : RingedSpace.{u}) : sheafify X ⊣ underlying X :=
  PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)

theorem iso_of_local (f : A ⟶ B) (h : Local f) : IsIso ((sheafify X).map f) := by
  have eq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{u}
    (𝟙 (ring X).obj)
  exact (congrArg (fun W ↦ W f) eq).mp h

theorem unit_local (A : pre X) : Local ((adj X).unit.app A) :=
  (J X).W_toSheafify A.presheaf

def raw (A : pre X) := underlying X ⋙ tensorRight A ⋙ sheafify X

def assoc (M N : Modules.Mod X) : raw (base M ⊗ base N) ≅
    (underlying X ⋙ tensorRight (base M)) ⋙ tensorRight (base N) ⋙ sheafify X :=
  Functor.isoWhiskerLeft (underlying X)
    (Functor.isoWhiskerRight (tensorRightTensor (base M) (base N)) (sheafify X))

def insert (M N : Modules.Mod X) :
    ((underlying X ⋙ tensorRight (base M)) ⋙ tensorRight (base N) ⋙ sheafify X) ⟶
    Modules.tensor M ⋙ Modules.tensor N :=
  Functor.whiskerRight (Functor.whiskerLeft (underlying X ⋙ tensorRight (base M)) (adj X).unit)
    (tensorRight (base N) ⋙ sheafify X)

def double (M : Modules.Mod X) (c : Framing N) :
    raw (base M ⊗ base N) ≅ Modules.tensor M ⋙ Modules.tensor N := by
  letI : ∀ L, IsIso ((insert M N).app L) := fun L ↦
    iso_of_local _ (whisker_local c _ (unit_local (prod (base L) M)))
  have : IsIso (insert M N) := NatIso.isIso_of_isIso_app _
  exact assoc M N ≪≫ asIso (insert M N)

def rawMap (f : A ⟶ B) : raw A ⟶ raw B :=
  Functor.whiskerLeft (underlying X)
    (Functor.whiskerRight ((tensoringRight (pre X)).map f) (sheafify X))

def rawIso (i : A ≅ B) : raw A ≅ raw B :=
  Functor.isoWhiskerLeft (underlying X)
    (Functor.isoWhiskerRight ((tensoringRight (pre X)).mapIso i) (sheafify X))

end Twist
end Descent
end ANNS.ChapterII.Ringed
