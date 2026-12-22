module

public import ANNSUedaBridge.FiniteJetRing

/-! # ANNS IV.2.21–22. Finite jet sheaves and restriction from the ambient analytic structure -/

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
namespace JetStage

abbrev Sec (J : DefiningIdeal R) (n : ℕ) (U : Opens C) := ↥(sections J n U)

def restrict (J : DefiningIdeal R) (n : ℕ) (i : V ⟶ U) : Sec J n U →+* Sec J n V where
  toFun f := ⟨fun p => f.val ⟨p.val,i.le p.property⟩,(predicate J n C).res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (J : DefiningIdeal R) (n : ℕ) (C : Set R.space) :
    (TopCat.of C).Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (Sec J n U.unop)
  map i := CommRingCat.ofHom (restrict J n i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The n-th finite jet is a sheaf of rings on the specified center. -/
def sheaf (J : DefiningIdeal R) (n : ℕ) (C : Set R.space) :
    (TopCat.of C).Sheaf CommRingCat.{0} :=
  ⟨presheaf J n C,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (predicate J n C))⟩

def fromOpen (J : DefiningIdeal R) (n : ℕ) {B : Opens R.space} (t : ∀ p : U,p.val.val ∈ B) :
    Ringed.Sections R.space B →+* Sec J n U where
  toFun s := ⟨fun p => Tower.take _ n (germAt R (t p) s),fun p =>
    ⟨B,s,t p,Eventually.of_forall fun _ _ _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun p => map_zero ((Tower.take (J.atPoint p.val.val) n).comp (germAt R (t p))))
  map_one' := Subtype.ext (funext fun p => map_one ((Tower.take (J.atPoint p.val.val) n).comp (germAt R (t p))))
  map_add' _ _ := Subtype.ext (funext fun p => map_add ((Tower.take (J.atPoint p.val.val) n).comp (germAt R (t p))) _ _)
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul ((Tower.take (J.atPoint p.val.val) n).comp (germAt R (t p))) _ _)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
