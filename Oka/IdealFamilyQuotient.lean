module

public import Oka.IdealFamilyMultiply
public import Oka.ParameterCoherence

/-! The sheaf of coefficients modulo a locally generated system of ideals and its stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : Ideals S)

abbrev subobject (M : SheafOfModules.{0} S) := constrained c (part c P M)
abbrev incl (M : SheafOfModules.{0} S) : subobject c P M ⟶ M := inclusion c (part c P M)
abbrev quotient (M : SheafOfModules.{0} S) := result c (part c P M)
abbrev proj (M : SheafOfModules.{0} S) : M ⟶ quotient c P M := reduce c (part c P M)

theorem support (M : SheafOfModules.{0} S) : moduleSupport (quotient c P M) ⊆ moduleSupport M :=
  Parameter.epi_support M (proj c P M)

variable {P}
include D

theorem Local.kernel (h : Local P) (hM : M.IsFiniteType) {p : Y} (x : ComplexStalk.G c M p) :
    ComplexStalk.morph c p (proj c P M) x = 0 ↔ x ∈ part c P M p :=
  (h.product D c hM).kernel c p x

theorem Local.coherent_subobject (h : Local P) (hM : Coherent S M) :
    Coherent S (subobject c P M) :=
  (h.product D c hM.1).coherent c hM

theorem Local.coherent (h : Local P) (hM : Coherent S M) :
    Coherent S (quotient c P M) :=
  (h.product D c hM.1).quotient c hM
end Oka.Grauert.IdealFamily
