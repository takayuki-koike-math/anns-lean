module

public import Oka.ClosedQuotientRelations
public import Oka.ClosedQuotientStructureIso
public import Oka.FiniteTransfer

/-! Coherence of quotient modules can be checked on the ambient space. In particular, the quotient structure sheaf is coherent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (c : ℂ →+* Coeff S ⊤)
variable (b : Atlas B) (h : IdealFamily.Local F)
variable {M N : SheafOfModules.{0} (sheaf D F (IdealFamily.zeros F))}

variable (hr : Coherent S (SheafOfModules.unit S))
include c b h hr

theorem coherent : Coherent (sheaf D F (zeros F)) (SheafOfModules.unit (sheaf D F (zeros F))) :=
  coherent_of_direct D F (direct_coherent D F c b h hr)

theorem coherent_iff [T2Space Y] :
    Coherent (sheaf D F (zeros F)) M ↔ Coherent S (push (projection D F (zeros F)) M) :=
  ⟨Transfer.push_coherent _ (finite_over D F b h) (direct_coherent D F c b h hr),
    coherent_of_direct D F⟩
end Oka.Grauert.ClosedQuotient
