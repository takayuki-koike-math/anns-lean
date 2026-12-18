module

public import Oka.AnalyticSpaceCohomologyFibre
public import Oka.CohomologyLinearMaps
public import Oka.RingedBackUnit

/-! The fibre in degree zero with the structure sheaf has the vector space of all its global functions, with its intrinsic complex scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)

open BaseChange

def globalSections (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) : ModuleCat.{0} ℂ :=
  let _ := Serre.sectionsModule X.scalars M
  ModuleCat.of ℂ (Sec M ⊤)

def globalEquiv (X : AnalyticSpace) (M : SheafOfModules.{0} X.R) :
    ↥(globalSections X M) ≃ₗ[ℂ] ↥(H X M 0) :=
  Serre.zeroEquiv X.scalars M

def coefficientEquiv (X : AnalyticSpace) {L N : SheafOfModules.{0} X.R}
    (q : ℕ) (e : L ≅ N) : ↥(H X L q) ≃ₗ[ℂ] ↥(H X N q) :=
  Serre.linearIso X.scalars q e

def structures (j : W ⟶ X) (q : ℕ) :
    ↥(H W ((BaseChange.pull j).obj (functions X)) q) ≃ₗ[ℂ] ↥(H W (functions W) q) :=
  coefficientEquiv W q (Ringed.backUnit j.lift.σ)

abbrev globalFunctions (X : AnalyticSpace) := globalSections X (functions X)

def fibreFunctions :
    ↥(group f (functions X) 0 y) ≃ₗ[ℂ] ↥(globalFunctions (fibreSpace f y)) :=
  (structures (pullback.fst f (pointIn y)) 0).trans (globalEquiv _ _).symm

def hZero : ℕ := Module.finrank ℂ ↥(globalFunctions (fibreSpace f y))

theorem hZero_eq : hZero f = dimension f (functions X) 0 :=
  funext fun p => (fibreFunctions f p).symm.finrank_eq
end Cohomology
end Oka.Grauert.AnalyticSpace
