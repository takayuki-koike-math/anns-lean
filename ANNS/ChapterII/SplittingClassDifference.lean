module

public import ANNS.ChapterII.SplittingClassLocal

/-! # ANNS II.3.108. The difference of two given local lifts on every common open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.SplittingClass

open Modules Descent Descent.Frame InternalHom
open SheafModules.Obstruction
attribute [local instance] ANNS.ChapterII.sections_additive
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C T : ShortComplex (Modules.Mod X)}
    (h : C.ShortExact) (hm : FiniteLocallyFree M) {ι : Type u} {U : ι → Opens X}

namespace Lifts

variable {a : M ⟶ C.X₃} (b : Lifts C a U) {D : Opens X}

def difference (i j : ι) (k : D ≤ U i) (l : D ≤ U j) :
    M.over D ⟶ C.X₁.over D :=
  (localHom M C.X₁ D).symm (overlap i j k l (b.rep h hm).gap)

def restrict (i : ι) (k : D ≤ U i) : M.over D ⟶ C.X₂.over D :=
  (localHom M C.X₂ D).symm (resM k (b.sections i))

theorem restrict_apply (i : ι) (k : D ≤ U i) {W : Opens X} (m : W ≤ D) (x : sec M W) :
    (b.restrict i k).val.app (op (under m)) x =
      (b.σ i).val.app (op (under (m.trans k))) x := rfl

theorem difference_comp (i j : ι) (k : D ≤ U i) (l : D ≤ U j) :
    b.difference h hm i j k l ≫ C.f.over D = b.restrict j l - b.restrict i k :=
  congrArg (localHom M C.X₂ D).symm
    (gap_ofSections (post_exact (framed hm) h) (s := globals M C.X₃ a)
      b.sections b.sections_lift i j k l)

theorem difference_add (i j k : ι) (l : D ≤ U i) (m : D ≤ U j) (n : D ≤ U k) :
    b.difference h hm i j l m + b.difference h hm j k m n = b.difference h hm i k l n :=
  congrArg (localHom M C.X₁ D).symm ((b.rep h hm).add i j k l m n)

end Lifts

end ANNS.ChapterII.Ringed.SplittingClass
