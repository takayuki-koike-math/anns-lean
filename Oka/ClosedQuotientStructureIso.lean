module

public import Oka.ClosedQuotientStructureKernel
public import Oka.ClosedQuotientInclusion

/-! The pushed structure sheaf is the categorical quotient by the defining ideal sheaf. -/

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

include b h
theorem structure_short :
    (ShortComplex.mk _ _ (structure_zero D F c)).ShortExact :=
  ShortComplex.ShortExact.mk' (structure_exact D F c) inferInstance
    (structure_epi D F (h.analytic D b).closed)

theorem structure_isIso :
    IsIso (cokernel.desc _ _ (structure_zero D F c)) := by
  have := (structure_exact D F c).mono_cokernelDesc
  have := structure_epi D F (h.analytic D b).closed
  have := epi_of_epi_fac (cokernel.π_desc _ _ (structure_zero D F c))
  exact isIso_of_mono_of_epi _

def structureIso :
    cokernel (idealSheaf c F).ι ≅ directStructure D F (zeros F) :=
  have := structure_isIso D F c b h
  asIso (cokernel.desc _ _ (structure_zero D F c))

theorem structure_comm :
    cokernel.π (idealSheaf c F).ι ≫ (structureIso D F c b h).hom =
      structureMap D F (zeros F) := cokernel.π_desc _ _ _

include c in
theorem direct_coherent (hr : Coherent S (SheafOfModules.unit S)) :
    Coherent S (directStructure D F (zeros F)) :=
  coherent_via_iso (structureIso D F c b h).symm
    (cokernel_coherent (idealSheaf c F).ι ((h.prescription c).finite c) hr)
end Oka.Grauert.ClosedQuotient
