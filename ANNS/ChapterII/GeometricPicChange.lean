module

public import ANNS.ChapterII.FramePullbackPicard
public import ANNS.ChapterII.GeometricPicComparison
public import ANNS.ChapterII.RingedMaps
public import ANNS.ChapterII.CechBaseComparison

/-! # ANNS II.3.104. A change of functions induces the same map in Picard, Čech and sheaf cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open FramePullback (onUnits picMap)
variable {T : TopCat.{0}} {C : Functions T} {Q : AddLocal T UnitGroup}

def induce (f : T ⟶ S)
    (hf : ∀ g : S → ℂ, ∀ x : T, B.good g (f x) → C.good (g ∘ f) x) :
    space C ⟶ space B := ⟨Functions.pullHom C B f hf⟩

namespace Matches
variable (a : Matches B P) (b : Matches C Q)
    (f : space C ⟶ space B) (g : P.sheaf ⟶ (BaseMap.push f.hom.base).obj Q.sheaf)
    (h : a.sheafIso.hom ≫ g = onUnits f ≫ (BaseMap.push f.hom.base).map b.sheafIso.hom)

include h in
theorem pull_cech (p : Pic (space B)) :
    b.cech (picMap f p) = BaseMap.pullGlobal f.hom.base g 1 (a.cech p) := by
  change globalCoeff b.sheafIso.hom 1 (remark_3_104 _ (picMap f p)) =
    BaseMap.pullGlobal f.hom.base g 1 (globalCoeff a.sheafIso.hom 1 (remark_3_104 _ p))
  rw [FramePullback.natural,BaseMap.pullGlobal_square _ _ _ _ _ h]

include h in
theorem pull_derived (p : Pic (space B)) :
    b.derived (picMap f p) = BaseMap.pullSheaf f.hom.base g 1 (a.derived p) := by
  rw [derived_apply,derived_apply,BaseMap.pullSheaf_global,a.pull_cech b f g h]

end Matches

end ANNS.ChapterII.Ringed.GeometricPic
