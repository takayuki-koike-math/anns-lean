module

public import ANNS.ChapterI.EuclideanFormHomotopy
public import Mathlib.Analysis.Convex.Star

/-! # I.8.45: the explicit radial Poincare primitive

On an open set star-shaped about zero the primitive is the actual Bochner
integral of t^p times contraction of eta(t x) with x. Its smoothness and
exterior derivative are proved from the actual cylinder homotopy identity.
The result holds in every degree and for complete real normed fibers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff Topology

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def radialMap (z : ℝ × E) : E := z.1 • z.2

theorem radialMap_smooth : ContDiff ℝ ∞ (radialMap (E := E)) :=
  contDiff_fst.smul contDiff_snd

theorem radialMap_fderiv (t s : ℝ) (x v : E) :
    fderiv ℝ (radialMap (E := E)) (t,x) (s,v)=s • x+t • v := by
  have hd := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (t,x))).smul
    ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := (t,x)))
  rw [show fderiv ℝ (radialMap (E := E)) (t,x)=
    t • ContinuousLinearMap.snd ℝ ℝ E+
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight x from hd.fderiv]
  simp [add_comm]

theorem radial_timeContraction (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) (t : ℝ) (x : E) :
    timeContraction (FormPullback.pullback radialMap η (t,x))=
      t^p • (η (t • x)).curryLeft x := by
  ext v
  change η (t • x) (fun i ↦ fderiv ℝ radialMap (t,x)
    (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i))=_
  have hv : (fun i ↦ fderiv ℝ (radialMap (E := E)) (t,x)
      (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i))=
      Matrix.vecCons x (fun j ↦ t • v j) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [radialMap_fderiv]
    · simp [radialMap_fderiv]
  rw [hv]
  change (η (t • x)).curryLeft x (fun j ↦ t • v j)=_
  simpa using ((η (t • x)).curryLeft x).map_smul_univ (fun _ ↦ t) v

def radialPrimitive (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) : E → E [⋀^Fin p]→L[ℝ] F :=
  homotopyOperator radialMap η 0 1

theorem radialPrimitive_eq_integral (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) (x : E) :
    radialPrimitive η x=∫ t in (0 : ℝ)..1,t^p • (η (t • x)).curryLeft x := by
  change (∫ t in (0 : ℝ)..1,timeContraction (FormPullback.pullback radialMap η (t,x)))=_
  apply intervalIntegral.integral_congr
  intro t _
  exact radial_timeContraction η t x

theorem radial_cylinder {U : Set E} (hs : StarConvex ℝ 0 U) :
    (uIcc (0 : ℝ) 1) ×ˢ U ⊆ radialMap ⁻¹' U := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa only [uIcc_of_le zero_le_one,mem_Icc] using ht
  exact hs.smul_mem hx ht'.1 ht'.2

theorem radialPrimitive_smooth {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    {η : E → E [⋀^Fin (p+1)]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (radialPrimitive η) U :=
  homotopyOperator_smooth (hU.preimage radialMap_smooth.continuous) hU
    radialMap_smooth.contDiffOn hη (fun _ hz ↦ hz) (radial_cylinder hs)

theorem pullback_identity (η : E → E [⋀^Fin p]→L[ℝ] F) (x : E) :
    FormPullback.pullback (fun y : E ↦ y) η x=η x := by
  ext v
  simp [FormPullback.pullback]

theorem pullback_constant_positive (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) (a x : E) :
    FormPullback.pullback (fun _ : E ↦ a) η x=0 := by
  ext v
  simp [FormPullback.pullback]

variable [CompleteSpace F]

theorem radialPrimitive_d {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    {η : E → E [⋀^Fin (p+1)]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U)
    (hclosed : EqOn (extDeriv η) 0 U) {x : E} (hx : x ∈ U) :
    extDeriv (radialPrimitive η) x=η x := by
  have hh := homotopy_closed_primitive (hU.preimage radialMap_smooth.continuous) hU hU
    radialMap_smooth.contDiffOn hη (fun _ hz ↦ hz) (radial_cylinder hs) hclosed hx
  simpa only [radialPrimitive,radialMap,one_smul,zero_smul,pullback_identity,pullback_constant_positive,sub_zero]
    using hh

theorem poincare_positive {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    {η : E → E [⋀^Fin (p+1)]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U)
    (hclosed : EqOn (extDeriv η) 0 U) :
    ∃ β : E → E [⋀^Fin p]→L[ℝ] F,ContDiffOn ℝ ∞ β U ∧ EqOn (extDeriv β) η U :=
  ⟨radialPrimitive η,radialPrimitive_smooth hU hs hη,fun _ hx ↦ radialPrimitive_d hU hs hη hclosed hx⟩

end ANNS.FormHomotopy
