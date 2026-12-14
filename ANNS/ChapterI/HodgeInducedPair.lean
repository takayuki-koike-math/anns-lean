module

public import ANNS.ChapterI.HodgeConnectionSymbol
public import ANNS.ChapterI.ExteriorHermitianBilinear

/-! # ANNS I.8.60 — exterior multiplication and insertion for the induced Hermitian metric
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

open Module
abbrev Frame (n : ℕ) := Basis (Fin n) ℝ (Chart n)
abbrev Gauge (r : ℕ) := Value r ≃L[ℂ] Fiber r

def dualVector (b : Frame n) (θ : Chart n →L[ℝ] ℝ) := ∑ i, θ (b i) • b i

theorem dualVector_eval (b : Frame n) (θ : Chart n →L[ℝ] ℝ) :
    θ (dualVector b θ) = ∑ i, θ (b i)^2 := by
  simp [dualVector,map_sum,map_smul,sq]

theorem scalar_wedge_adjoint (b : Frame n) (θ : Chart n →L[ℝ] ℝ)
    (a : Chart n [⋀^Fin p]→L[ℝ] ℂ) (c : Chart n [⋀^Fin (p+1)]→L[ℝ] ℂ) :
    coefficientPair b (p+1) (wedge θ a) c =
      coefficientPair b p a (contractionCLM (dualVector b θ) p c) := by
  have h : contractionCLM (dualVector b θ) p c = ∑ i,θ (b i) • contractionCLM (b i) p c := by
    change c.curryLeft (∑ i,θ (b i) • b i) = _
    simp only [map_sum,map_smul]
    rfl
  rw [expand_wedge b,h,← coefficientPairBilinear_apply,← coefficientPairBilinear_apply b p]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,
    coefficientPairBilinear_apply,coefficientPair_wedge]

def component (L : Value r →L[ℝ] ℂ) (u : Model n r p) :=
  L.compContinuousAlternatingMap u

theorem component_wedge (L : Value r →L[ℝ] ℂ) (θ : Chart n →L[ℝ] ℝ) (u : Model n r p) :
    component L (wedge θ u) = wedge θ (component L u) := by
  ext t
  change L (wedge θ u t) = _
  simp only [wedge_apply,map_sum,map_zsmul,map_smul]
  rfl

def axisFunctional (e : Gauge r) (i : Fin r) : Value r →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.restrictScalars ℝ)

/-- The Hermitian product in orthonormal tangent and coefficient frames.
The scalar pairing's argument order is reversed to follow mathlib's convention. -/
def formPair (b : Frame n) (e : Gauge r) (u v : Column n r p) : ℂ :=
  ∑ i,coefficientPair b p (component (axisFunctional e i) ((encode n r p).symm v))
    (component (axisFunctional e i) ((encode n r p).symm u))

theorem formPair_wedge (b : Frame n) (e : Gauge r) (θ : Chart n →L[ℝ] ℝ)
    (u : Column n r (p+1)) (v : Column n r p) :
    formPair b e u (wedgeMatrix r p θ v) =
      formPair b e (contractMatrix r p (dualVector b θ) u) v := by
  simp only [formPair,wedgeMatrix,contractMatrix,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  change coefficientPair b (p+1) (component _ (wedge θ _)) _ = _
  rw [component_wedge,scalar_wedge_adjoint]
  rfl

end ANNS.Hodge
