module

public import ANNSUedaBridge.FiniteJetIdentification

/-! # ANNS IV.2.21–22. The ringed space model of the finite jet and its projection from the ambient space -/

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


variable {B A : Opens R.space}

variable {W : Opens (thick J n).base}

def quotientSections (J : DefiningIdeal R) (n : ℕ) (W : Opens (thick J n).base) :
    Sec J n W ≃+* (thick J n).ring W where
  toFun s := ⟨fun p => coincide J n p.val (s.val p),(regular_iff (W:=W) s.val).mp s.property⟩
  invFun t := ⟨fun p => (coincide J n p.val).symm (t.val p),by
    refine (regular_iff (J:=J) (n:=n) (W:=W) (fun p => (coincide J n p.val).symm (t.val p))).mpr ?_
    simp only [RingEquiv.apply_symm_apply]
    exact t.property⟩
  left_inv s := Subtype.ext (funext fun p => (coincide J n p.val).symm_apply_apply (s.val p))
  right_inv t := Subtype.ext (funext fun p => (coincide J n p.val).apply_symm_apply (t.val p))
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul (coincide J n p.val) _ _)
  map_add' _ _ := Subtype.ext (funext fun p => map_add (coincide J n p.val) _ _)

theorem quotient_from_open (J : DefiningIdeal R) (n : ℕ) (s : Ringed.Sections R.space B) :
    quotientSections J n ((thick J n).pre B)
      (fromOpen J n (fun p => p.property) s) = (thick J n).restriction B s := rfl

def quotientPresheaf (J : DefiningIdeal R) (n : ℕ) :
    presheaf J n (thick J n).support ≅ (thick J n).presheaf :=
  NatIso.ofComponents (fun U => (quotientSections J n U.unop).toCommRingCatIso)
    (by intros; rfl)

def quotientSheaf (J : DefiningIdeal R) (n : ℕ) :
    sheaf J n (thick J n).support ≅ (thick J n).sheaf :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (thick J n).base)
    CommRingCat).preimageIso (quotientPresheaf J n)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
