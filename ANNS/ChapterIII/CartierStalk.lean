module

public import ANNS.ChapterIII.CartierSeparation
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # ANNS III.2.67. The stalk of the quotient sheaf is the quotient of the groups of units of the local rings -/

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

open TopCat

scoped instance groupColimits : HasColimits CommGrpCat.{0} :=
  Adjunction.has_colimits_of_equivalence commGroupAddCommGroupEquivalence.functor

def evaluate (R : LocRingSpC) {U : Opens R.space} (p : U) :
    Section R U →* Fiber R p.val where
  toFun d := d.val p
  map_one' := rfl
  map_mul' _ _ := rfl

def cocone (R : LocRingSpC) (x : R.space) :
    Cocone ((OpenNhds.inclusion x).op ⋙ Cartier.presheaf R) where
  pt := CommGrpCat.of (Fiber R x)
  ι := { app := fun U ↦ CommGrpCat.ofHom (evaluate R (U := U.unop.val) ⟨x,U.unop.property⟩)
         naturality := fun _ _ _ ↦ rfl }

def atStalk (R : LocRingSpC) (x : R.space) : (Cartier.presheaf R).stalk x →* Fiber R x :=
  (colimit.desc _ (cocone R x)).hom

theorem atStalk_germ (d : Section R U) (hx : x ∈ U) :
    atStalk R x ((Cartier.presheaf R).germ U x hx d) = d.val ⟨x,hx⟩ :=
  colimit.ι_desc_apply (cocone R x) (op ⟨U,hx⟩) d

theorem atStalk_injective (R : LocRingSpC) (x : R.space) :
    Function.Injective (atStalk R x) := by
  intro a b
  obtain ⟨U,hu,d,rfl⟩ := (Cartier.presheaf R).exists_germ_eq a
  obtain ⟨V,hv,e,rfl⟩ := (Cartier.presheaf R).exists_germ_eq b
  rw [atStalk_germ,atStalk_germ]
  intro he
  obtain ⟨W,hw,i,j,he'⟩ := near_equal hu hv he
  rw [← (Cartier.presheaf R).germ_res_apply (homOfLE i) x hw d,
    ← (Cartier.presheaf R).germ_res_apply (homOfLE j) x hw e]
  exact congrArg ((Cartier.presheaf R).germ W x hw) he'

theorem atStalk_surjective (h : ExtendsRegular R x) : Function.Surjective (atStalk R x) := by
  intro a
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (unitMap (LocalRing R x)).range a
  obtain ⟨V,hx,f,hf⟩ := extends_units h u
  refine ⟨(Cartier.presheaf R).germ V x hx (principal R V f),?_⟩
  rw [atStalk_germ]
  exact (congrArg (cl _) hf).trans hu

def quotientStalk (h : IsComplexSpace R) (x : R.space) :
    (Cartier.presheaf R).stalk x ≃* Fiber R x :=
  MulEquiv.ofBijective (atStalk R x) ⟨atStalk_injective R x,
    atStalk_surjective (extends_coherent h.coherent x)⟩

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
