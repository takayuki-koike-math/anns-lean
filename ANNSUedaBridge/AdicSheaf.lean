module

public import ANNSUedaBridge.AdicSheafRing

/-! # ANNS IV.6.1–4 and IV.6.15. The completed structure sheaf on the center as a sheaf of commutative rings -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Model

abbrev Sec (J : DefiningIdeal R) (U : Opens C) := ↥(sections J U)

def restrict (J : DefiningIdeal R) (i : V ⟶ U) : Sec J U →+* Sec J V where
  toFun f := ⟨fun p => f.val ⟨p.val,i.le p.property⟩,(predicate J C).res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (J : DefiningIdeal R) (C : Set R.space) :
    (TopCat.of C).Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (Sec J U.unop)
  map i := CommRingCat.ofHom (restrict J i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sections are compatible jets, locally in the image of holomorphic
sections order by order. The underlying space is the specified center. -/
def completed (J : DefiningIdeal R) (C : Set R.space) :
    (TopCat.of C).Sheaf CommRingCat.{0} :=
  ⟨presheaf J C,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (predicate J C))⟩

def fromOpen (J : DefiningIdeal R) {B : Opens R.space} (t : ∀ p : U,p.val.val ∈ B) :
    Ringed.Sections R.space B →+* Sec J U where
  toFun s := ⟨fun p => Tower.of _ (germAt R (t p) s),fun p _ =>
    ⟨B,s,t p,Eventually.of_forall fun _ _ _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun p => map_zero ((Tower.of (J.atPoint p.val.val)).comp (germAt R (t p))))
  map_one' := Subtype.ext (funext fun p => map_one ((Tower.of (J.atPoint p.val.val)).comp (germAt R (t p))))
  map_add' _ _ := Subtype.ext (funext fun p => map_add ((Tower.of (J.atPoint p.val.val)).comp (germAt R (t p))) _ _)
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul ((Tower.of (J.atPoint p.val.val)).comp (germAt R (t p))) _ _)

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
