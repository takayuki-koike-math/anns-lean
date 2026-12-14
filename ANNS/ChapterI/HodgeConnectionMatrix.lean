module

public import ANNS.ChapterI.HodgeFirstOrder
public import ANNS.ChapterI.BundleConnectionContinuity
public import ANNS.ChapterI.ExteriorCoordinateOperators

/-! # Express the actual covariant exterior derivative in the finite frames of the alternating bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

open ConnectionForms ExteriorSymbol
variable {p : ℕ}


abbrev Value (r : ℕ) := (Fin r → ℂ) →L[ℂ] ℂ
abbrev Model (n r p : ℕ) := DualFormBundle.Model (E := Chart n) (Fin r → ℂ) (Fin p)
abbrev rank (n r p : ℕ) := DualFormBundle.rank (E := Chart n) (Fin r → ℂ) (Fin p)
abbrev Column (n r p : ℕ) := Fiber (rank n r p)
abbrev Potential (n r : ℕ) := Chart n → OneForm (Chart n) (Value r)

local instance modelGroup {n r p : ℕ} : NormedAddCommGroup (Model n r p) := inferInstance
local instance modelReal {n r p : ℕ} : NormedSpace ℝ (Model n r p) := inferInstance
local instance modelComplex {n r p : ℕ} : NormedSpace ℂ (Model n r p) := inferInstance
local instance oneGroup {n r : ℕ} : NormedAddCommGroup (OneForm (Chart n) (Value r)) := inferInstance
local instance oneReal {n r : ℕ} : NormedSpace ℝ (OneForm (Chart n) (Value r)) := inferInstance
local instance oneComplex {n r : ℕ} :
    NormedSpace ℂ (OneForm (Chart n) (Value r)) := inferInstance

def encode (n r p : ℕ) : Model n r p ≃L[ℂ] Column n r p :=
  DualFormBundle.modelEquiv (E := Chart n) (Fin r → ℂ) (Fin p)

def wedgeMatrix (r p : ℕ) (θ : Chart n →L[ℝ] ℝ) :
    System.Map (rank n r p) (rank n r (p+1)) :=
  (encode n r (p+1)).toContinuousLinearMap.comp
    ((wedgeCLM (F := Value r) θ p).comp (encode n r p).symm.toContinuousLinearMap)

def contractMatrix (r p : ℕ) (v : Chart n) :
    System.Map (rank n r (p+1)) (rank n r p) :=
  (encode n r p).toContinuousLinearMap.comp
    ((contractionCLM (F := Value r) v p).comp (encode n r (p+1)).symm.toContinuousLinearMap)

def matrixZero (p : ℕ) (Y : Potential n r) (y : Chart n) :
    System.Map (rank n r p) (rank n r (p+1)) :=
  (encode n r (p+1)).toContinuousLinearMap.comp
    (((action (Chart n) (Value r) p).flip (Y y)).comp (encode n r p).symm.toContinuousLinearMap)

def axisWedge (r p : ℕ) (i : Fin n) : System.Map (rank n r p) (rank n r (p+1)) :=
  wedgeMatrix r p (coordinateCovector (Pi.basisFun ℝ (Fin n)) i)

def connectionMatrix (p : ℕ) (Y : Potential n r) :
    System n (rank n r p) (rank n r (p+1)) 1 :=
  System.first (matrixZero p Y) (axisWedge r p)

theorem connectionMatrix_smooth (p : ℕ) {Y : Potential n r} (hY : ContDiffOn ℝ ∞ Y U) :
    (connectionMatrix p Y).Smooth U := by
  apply System.first_smooth
  intro v
  exact ((encode n r (p+1)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (((action (Chart n) (Value r) p ((encode n r p).symm v)).restrictScalars ℝ).contDiff.comp_contDiffOn hY)

theorem connectionMatrix_act (Y : Potential n r) {u : Chart n → Column n r p}
    (hu : DifferentiableAt ℝ u x) :
    (connectionMatrix p Y).act u x =
      encode n r (p+1) (covariantExterior (Chart n) (Value r) p Y
        (fun z ↦ (encode n r p).symm (u z)) x) := by
  let L : Column n r p →L[ℝ] Model n r p := (encode n r p).symm.toContinuousLinearMap.restrictScalars ℝ
  have he : fderiv ℝ (fun z ↦ (encode n r p).symm (u z)) x = L.comp (fderiv ℝ u x) :=
    (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [connectionMatrix,System.first_act _ _ hu,covariantExterior,
    extDeriv_coordinate (Pi.basisFun ℝ (Fin n)),he,map_add,map_sum,add_comm (matrixZero p Y x (u x))]
  rfl

end ANNS.Hodge
