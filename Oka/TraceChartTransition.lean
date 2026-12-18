module

public import Oka.TraceChartCoefficients

/-! The chart identifications intertwine all quotient maps, not only adjacent steps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}
variable (l : Local P) {W : Equations S p (P p)} (w : Fits W)

variable (M : SheafOfModules.{0} R)

abbrev shrink (W : Equations S p (P p)) (e : n ≤ m) :
    truncation u M p W m ⟶ truncation u M p W n :=
  Adic.arrow (openLift u W.U) (𝟙 (localSource (f := f) M W.U)) (mixed_le W.list e)

@[reassoc]
theorem shrink_comm (W : Equations S p (P p)) (e : n ≤ m) :
    projection u p M W m ≫ shrink u p M W e = projection u p M W n :=
  (Adic.out_arrow (openLift u W.U) (𝟙 _) (mixed_le W.list e)).trans (Category.id_comp _)

theorem coeff_down (e : n ≤ m) :
    shrink u p M W e ≫ (coeff u p d l w M n).hom =
      (coeff u p d l w M m).hom ≫ restricted (f := f) W.U (TraceTower.transition u d M l e) := by
  rw [← cancel_epi (projection u p M W m),shrink_comm_assoc,coeff_comm,coeff_comm_assoc]
  unfold restricted
  rw [← Functor.map_comp,TraceTower.project]
end Oka.Grauert.TraceChart
