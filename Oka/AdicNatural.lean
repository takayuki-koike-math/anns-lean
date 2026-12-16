module

public import Oka.AdicFormalFunctions

/-! Naturality of the finite and completed comparisons with respect to an arbitrary module morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))



def byQuotients (n : ℕ) : residue D c p (Parameter.image u M q) (mixed l n) →ₗ[ℂ]
    residue D c p (Parameter.image u N q) (mixed l n) :=
  Submodule.mapQ _ _ (pushMap u q c p w)
    (fun _ h => morph_mem D c p (((direct u.σ).rightDerived q).map w) h)

theorem quotients_down (k n : ℕ)
    (x : residue D c p (Parameter.image u M q) (mixed l (k+n))) :
    (powers D c p (Parameter.image u N q) l).arrows k n (byQuotients u w q c p l (k+n) x) =
      byQuotients u w q c p l n ((powers D c p (Parameter.image u M q) l).arrows k n x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

def byCompletion : completed D c p (Parameter.image u M q) l →ₗ[ℂ]
    completed D c p (Parameter.image u N q) l :=
  Tower.map (byQuotients u w q c p l) (quotients_down u w q c p l)

abbrev termMap (n : ℕ) := arrow u w (Refines.refl (mixed l n))

theorem termMap_down (k n : ℕ) :
    termMap u w l (k+n) ≫ arrow u (𝟙 N) (mixed_le l (Nat.le_add_left n k)) =
      arrow u (𝟙 M) (mixed_le l (Nat.le_add_left n k)) ≫ termMap u w l n := by
  rw [termMap,termMap,arrow_comp,arrow_comp,Category.id_comp,Category.comp_id]

theorem images_down (k n : ℕ) (x : E u q c p (Q u M (mixed l (k+n)))) :
    (images u N q c p l).arrows k n (pushMap u q c p (termMap u w l (k+n)) x) =
      pushMap u q c p (termMap u w l n) ((images u M q c p l).arrows k n x) := by
  simp only [Tower.Diagram.arrows,images,step,← push_comp]
  rw [termMap_down u w l k n]

def byImages : formalImages u M q c p l →ₗ[ℂ] formalImages u N q c p l :=
  Tower.map (fun n => pushMap u q c p (termMap u w l n)) (images_down u w q c p l)

theorem natural_compare (n : ℕ) (x : residue D c p (Parameter.image u M q) (mixed l n)) :
    compare u N q c p (mixed l n) (byQuotients u w q c p l n x) =
      pushMap u q c p (termMap u w l n) (compare u M q c p (mixed l n) x) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (toCut_natural u q c p w (Refines.refl (mixed l n)) x).symm

theorem natural (x : completed D c p (Parameter.image u M q) l) :
    formal u N q c p l (byCompletion u w q c p l x) =
      byImages u w q c p l (formal u M q c p l x) :=
  Subtype.ext (funext fun n => natural_compare u w q c p l n (x.val n))

end Oka.Grauert.Adic
