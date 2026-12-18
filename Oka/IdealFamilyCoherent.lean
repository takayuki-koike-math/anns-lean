module

public import Oka.IdealFamilyCondition

/-! Coherence and the quotient by a locally generated prescription on a coherent sheaf. -/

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
variable {I J : Type}

variable {P : ∀ y, Part c M y}

theorem FinitelyGenerated.finite (k : FinitelyGenerated c P) :
    (constrained c P).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  obtain ⟨U,hp,I,fI,s,h⟩ := k p
  refine ⟨U,hp,I,fI,vectors c s h,generate_inside c (condition c P) _ ?_⟩
  intro y hy
  exact (k.image c y).trans (h y hy)

theorem FinitelyGenerated.coherent (k : FinitelyGenerated c P) (hm : Coherent S M) :
    Coherent S (constrained c P) :=
  coherent_of_mono S (inclusion c P) (k.finite c) hm

theorem FinitelyGenerated.quotient (k : FinitelyGenerated c P) (hm : Coherent S M) :
    Coherent S (result c P) :=
  cokernel_coherent (inclusion c P) (k.finite c) hm
end Oka.Grauert.IdealFamily
