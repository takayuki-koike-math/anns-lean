module

public import Oka.ClosedQuotientCharacter
public import Oka.SteinSubspaceSheaf

/-! The morphism of ring sheaves from quotient functions to the reduced induced functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (l : ∀ p : E, F p.val ≤ maximal D p.val)

abbrev number (x : P) : Coeff (sheaf D F E) P →+* ℂ :=
  (character D F l x.val).comp (eval D F x)

theorem number_ambient (i : ∀ x : P, x.val.val ∈ U) (x : P) (a : Coeff S U) :
    number D F l x (fromAmbient D F i a) = B.ev ⟨x.val.val,i x⟩ (D.map U a) :=
  character_value D F l (i x) a

theorem regular (a : Coeff (sheaf D F E) P) :
    (Induced.pre B E).sheafify.pred (U := P) (fun x => number D F l x a) := by
  intro x
  obtain ⟨Q,hq,j,U,i,v,h⟩ := local_ambient D F a x.property
  refine ⟨Q,hq,homOfLE j,U,i,D.map U v,fun y => ?_⟩
  change B.ev _ _ = number D F l y (ρ (sheaf D F E) j a)
  rw [h,number_ambient]

def reduceSec (P : Opens E) : Coeff (sheaf D F E) P →+* Coeff (B.induced E).R P where
  toFun a := ⟨fun x => number D F l x a,regular D F l a⟩
  map_one' := (B.induced E).ext fun x => map_one (number D F l x)
  map_zero' := (B.induced E).ext fun x => map_zero (number D F l x)
  map_add' a b := (B.induced E).ext fun x => map_add (number D F l x) a b
  map_mul' a b := (B.induced E).ext fun x => map_mul (number D F l x) a b

def reduction : sheaf D F E ⟶ (B.induced E).R where
  hom := {
    app P := RingCat.ofHom (reduceSec D F l P.unop)
    naturality := by
      intro P Q i
      ext s
      rfl }

theorem reduce_value (x : P) (a : Coeff (sheaf D F E) P) :
    (B.induced E).ev x (ringPart (reduction D F l) P a) = number D F l x a := rfl

theorem reduce_ambient (i : ∀ x : P, x.val.val ∈ U) (x : P) (a : Coeff S U) :
    (B.induced E).ev x (ringPart (reduction D F l) P (fromAmbient D F i a)) =
      B.ev ⟨x.val.val,i x⟩ (D.map U a) :=
  number_ambient D F l i x a
end Oka.Grauert.ClosedQuotient
