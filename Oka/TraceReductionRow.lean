module

public import Oka.TraceReductionPurity

/-! An exact row and its reduction, with the morphism induced by coefficient projections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (l : Local P) (x : X)

variable (C : ShortComplex (SheafOfModules.{0} R))

abbrev arrow (v : M ⟶ N) := TraceTower.change u d v l le_rfl

@[reassoc]
theorem comm (v : M ⟶ N) :
    TraceIdeal.out u d P M ≫ arrow u d l v = v ≫ TraceIdeal.out u d P N :=
  TraceTower.comm u d v l le_rfl

theorem zero : arrow u d l C.f ≫ arrow u d l C.g = 0 := by
  rw [← cancel_epi (TraceIdeal.out u d P C.X₁),comm_assoc,comm,← Category.assoc,
    C.zero,zero_comp,comp_zero]

def row : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (arrow u d l C.f) (arrow u d l C.g) (zero u d l C)

def project : C ⟶ row u d l C :=
  ShortComplex.homMk (TraceIdeal.out u d P C.X₁) (TraceIdeal.out u d P C.X₂)
    (TraceIdeal.out u d P C.X₃) (comm u d l C.f) (comm u d l C.g)

theorem at_stalk (v : M ⟶ N) (x : X) (y : G d M x) :
    morph d x (arrow u d l v) (morph d x (TraceIdeal.out u d P M) y) =
      morph d x (TraceIdeal.out u d P N) (morph d x v y) := by
  rw [← ComplexStalk.comp,comm,ComplexStalk.comp]
end Oka.Grauert.TraceReduction
