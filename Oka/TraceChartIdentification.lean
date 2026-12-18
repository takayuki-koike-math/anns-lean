module

public import Oka.TraceChartPowers

/-! Identify any quotient presented by a finite list with the successive quotient by that list. -/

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

variable {L : List (Coeff S ⊤)}
variable (h : Presents d (IdealFamily.pulled u (fun y => germIdeal y L)) v)

include h in
theorem exists_identification :
    ∃ e : Adic.Q u M L ≅ N, Adic.out u M L ≫ e.hom = v := by
  obtain ⟨w,t⟩ := (h.kills d).through u d (l := L) (fun _ => le_rfl)
  have a := finite_pulled u d M L
  have b : IsIso w := (ClosedChange.iso_iff d w).mpr fun x =>
    (a.at_stalk d x).bijective d (h.at_stalk d x) t
  exact ⟨asIso w,t⟩

def identification : Adic.Q u M L ≅ N :=
  (exists_identification u d h).choose

@[reassoc]
theorem identifies : Adic.out u M L ≫ (identification u d h).hom = v :=
  (exists_identification u d h).choose_spec
end Oka.Grauert.TraceChart
