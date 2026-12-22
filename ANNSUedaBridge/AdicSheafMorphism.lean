module

public import ANNSUedaBridge.AdicSheaf
public import ANNSUedaBridge.AdicSheafRegular

/-! # ANNS IV.6.1–4 and IV.6.15. Canonical comparison on sections and its compatibility with ambient sections -/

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

variable (q : Finer J D)

/-- The exponent at a point need not equal the one used on any of its
neighbors. The argument in valid first chooses a local bound and then
uses independence of that bound. -/
def convert (U : Opens C) : Sec J U →+* Sec D U where
  toFun f := ⟨fun p => changeRing (refines q p.val.val) (f.val p),valid q f.property⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (changeRing (refines q p.val.val)))
  map_one' := Subtype.ext (funext fun p => map_one (changeRing (refines q p.val.val)))
  map_add' _ _ := Subtype.ext (funext fun p => map_add (changeRing (refines q p.val.val)) _ _)
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul (changeRing (refines q p.val.val)) _ _)

theorem convert_open {B : Opens R.space} (t : ∀ p : U,p.val.val ∈ B)
    (s : Ringed.Sections R.space B) :
    convert q U (fromOpen J t s) = fromOpen D t s :=
  Subtype.ext (funext fun p => Tower.change_of (refines q p.val.val) (germAt R (t p) s))

theorem convert_restrict (i : V ⟶ U) (s : Sec J U) :
    convert q V (restrict J i s) = restrict D i (convert q U s) := rfl

theorem invert (v : Finer D J) (s : Sec J U) :
    convert v U (convert q U s) = s := by
  apply Subtype.ext
  exact funext fun p => Tower.cancel (refines q p.val.val) (refines v p.val.val) (s.val p)

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
