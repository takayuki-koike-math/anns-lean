module

public import ANNS.ChapterI.HodgeConnectionMatrix
public import ANNS.ChapterI.HodgeSymbolAlgebra

/-! # ANNS I.8.60 — symbol of the covariant derivative in arbitrary rank and degree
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

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

open ContinuousAlternatingMap Module

theorem expand_wedge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Basis (Fin n) ℝ (Chart n)) (θ : Chart n →L[ℝ] ℝ)
    (a : Chart n [⋀^Fin p]→L[ℝ] F) :
    wedge θ a = ∑ i, θ (b i) • wedge (coordinateCovector b i) a := by
  have h : wedge θ a = ∑ i,wedge (coordinateCovector b i) (θ (b i) • a) := by
    unfold wedge
    conv_lhs => rw [linearMap_coordinate_expansion b (θ.smulRight a)]
    exact _root_.map_sum (alternatizeUncurryFinCLM ℝ (Chart n) F) _ _
  refine h.trans (Finset.sum_congr rfl ?_)
  intro i _
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm (θ (b i)),smul_comm (θ (b i))]

def tuple (θ : Chart n →L[ℝ] ℝ) : Chart n := fun i ↦ θ (Pi.basisFun ℝ (Fin n) i)

theorem connectionMatrix_principal (p : ℕ) (Y : Potential n r)
    (y : Chart n) (θ : Chart n →L[ℝ] ℝ) (u : Column n r p) :
    (connectionMatrix p Y).principal y (tuple θ) u = wedgeMatrix r p θ u := by
  rw [connectionMatrix,System.first_principal]
  change _ = encode n r (p+1) (wedge θ ((encode n r p).symm u))
  rw [expand_wedge (Pi.basisFun ℝ (Fin n)),_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((encode n r (p+1)).toContinuousLinearMap.map_smul_of_tower (θ (Pi.basisFun ℝ (Fin n) i))
    (wedge (coordinateCovector (Pi.basisFun ℝ (Fin n)) i) ((encode n r p).symm u))).symm

theorem contractMatrix_wedge_zero (θ : Chart n →L[ℝ] ℝ) (v : Chart n) (u : Column n r 0) :
    contractMatrix r 0 v (wedgeMatrix r 0 θ u) = θ v • u := by
  simp only [contractMatrix,wedgeMatrix,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  change encode n r 0 (contractionCLM v 0 (wedge θ _)) = _
  rw [contraction_wedge_zero]
  exact ((encode n r 0).toContinuousLinearMap.map_smul_of_tower (θ v)
    ((encode n r 0).symm u)).trans (congrArg (θ v • ·) ((encode n r 0).apply_symm_apply u))

theorem contractMatrix_wedge_add (θ : Chart n →L[ℝ] ℝ) (v : Chart n) (u : Column n r (p+1)) :
    contractMatrix r (p+1) v (wedgeMatrix r (p+1) θ u) +
      wedgeMatrix r p θ (contractMatrix r p v u) = θ v • u := by
  simp only [contractMatrix,wedgeMatrix,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,← map_add]
  change encode n r (p+1) (contractionCLM v (p+1) (wedge θ _) + wedge θ _) = _
  rw [contraction_wedge_add]
  exact ((encode n r (p+1)).toContinuousLinearMap.map_smul_of_tower (θ v)
    ((encode n r (p+1)).symm u)).trans
      (congrArg (θ v • ·) ((encode n r (p+1)).apply_symm_apply u))

end ANNS.Hodge
