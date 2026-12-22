module

public import ANNS.ChapterIII.LocalCrossingSingular
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits

/-! # ANNS III.2.71–72. An open cover of the coproduct of locally ringed spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

variable (X : ι → LocRingSpC)

abbrev diagram := Discrete.functor (fun i => (X i).space)

abbrev sumSpace := LocallyRingedSpace.coproduct (diagram X)

abbrev leg (i : ι) : (X i).space ⟶ sumSpace X :=
  (LocallyRingedSpace.coproductCofan (diagram X)).ι.app ⟨i⟩

theorem leg_open (i : ι) : LocallyRingedSpace.IsOpenImmersion (leg X i) :=
  inferInstanceAs (SheafedSpace.IsOpenImmersion
    (colimit.ι (diagram X ⋙ LocallyRingedSpace.forgetToSheafedSpace) (Discrete.mk i)))

theorem cover (x : sumSpace X) : ∃ (i : ι) (p : (X i).space), (leg X i).base p = x := by
  obtain ⟨⟨i⟩,p,h⟩ := SheafedSpace.colimit_exists_rep
    (diagram X ⋙ LocallyRingedSpace.forgetToSheafedSpace) x
  exact ⟨i,p,h⟩

def descend {Y : LocallyRingedSpace} (f : ∀ i, (X i).space ⟶ Y) : sumSpace X ⟶ Y :=
  (LocallyRingedSpace.coproductCofanIsColimit (diagram X)).desc (Cofan.mk Y f)

theorem descend_leg {Y : LocallyRingedSpace} (f : ∀ i, (X i).space ⟶ Y) (i : ι) :
    leg X i ≫ descend X f = f i :=
  (LocallyRingedSpace.coproductCofanIsColimit (diagram X)).fac (Cofan.mk Y f) ⟨i⟩

theorem sum_ext {Y : LocallyRingedSpace} {f g : sumSpace X ⟶ Y}
    (e : ∀ i, leg X i ≫ f = leg X i ≫ g) : f = g :=
  (LocallyRingedSpace.coproductCofanIsColimit (diagram X)).hom_ext fun i => e i.as

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
