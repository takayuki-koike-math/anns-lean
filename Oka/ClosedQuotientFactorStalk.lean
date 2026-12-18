module

public import Oka.ClosedQuotientProjectionStalk
public import Oka.GermFamilyUnique

/-! Stalkwise factorization through the quotient and local realizability of the resulting maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction GermFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x : X}
variable (e : ∀ x : X, f x ∈ E)
variable {φ : ∀ x : X, stalk S (f x) →+* stalk R x}
variable (k : ∀ x, F (f x) ≤ RingHom.ker (φ x)) (h : OpenMembership F)

def into (f : TopCat.of X ⟶ TopCat.of Y) (e : ∀ x, f x ∈ E) :
    TopCat.of X ⟶ TopCat.of E := TopCat.ofHom ⟨fun x => ⟨f x,e x⟩,f.hom.continuous.subtype_mk _⟩

theorem into_inclusion : into f e ≫ Restriction.inclusion E = f := rfl

def onResidue (x : X) : Residue D F (f x) →+* stalk R x :=
  let _ := StalkRing.ring D (f x)
  Ideal.Quotient.lift (F (f x)) (φ x) (fun _ hv => k x hv)

def factorAt (x : X) : stalk (sheaf D F E) (into f e x) →+* stalk R x :=
  (onResidue D F k x).comp (stalkEquiv D F h (into f e x)).toRingHom

theorem factorAt_mk (x : X) (s : stalk S (f x)) :
    factorAt D F e k h x (stalkMap D F (into f e x) s) = φ x s := by
  change onResidue D F k x (stalkEquiv D F h _ (stalkMap D F (into f e x) s)) = _
  rw [stalkEquiv_map]
  rfl

theorem factorAt_germ (t : f x ∈ U) (a : Coeff S U) :
    factorAt D F e k h x (germ (sheaf D F E) (show into f e x ∈ Restriction.cut E U from t)
      (project D F E U a)) = φ x (germ S t a) := by
  rw [← stalkMap_germ D F (p := into f e x) t,factorAt_mk]
  rfl

theorem can_factor (r : Realizable φ) : Realizable (factorAt D F e k h) := by
  intro P a z
  let p := into f e z.val
  have hp : p ∈ P := z.property
  obtain ⟨U,hu,_,j,s,d⟩ := local_project D F a hp (show p.val ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨L,i,hl,v,g⟩ := r U s ⟨z.val,hu⟩
  have m : L ≤ Transfer.pre (into f e) P := fun _ hx => j (i hx)
  refine ⟨L,m,hl,v,fun y => ?_⟩
  have t : f y.val ∈ U := i y.property
  have w : into f e y.val ∈ Restriction.cut E U := t
  refine (g y).trans ?_
  change φ y.val (germ S t s) = factorAt D F e k h y.val (germ _ (j w) a)
  rw [← StalkRing.restrict _ j w,d,factorAt_germ]
end Oka.Grauert.ClosedQuotient
