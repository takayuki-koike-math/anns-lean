module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth
public import ANNS.ChapterI.CylinderZeroHomotopy

/-! # I.8.42: integrated pullback homotopies with general manifold target

Only smoothness on an open neighborhood of the time cylinder is required.
The homotopy is the actual Bochner integral of time contraction. Naturality
of the manifold exterior derivative and the proved cylinder formula give
the identity, including its separate degree-zero endpoint formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open Set Function Bundle MeasureTheory
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldTargetHomotopy
open ManifoldExteriorDerivative FormHomotopy

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}

theorem horizontal_pullback_slice (H : ℝ × V → M)
    (η : Section (E := E) (M := M) p) {t : ℝ} {x : V}
    (hH : MDifferentiableAt 𝓘(ℝ,ℝ × V) 𝓘(ℝ,E) H (t,x)) :
    horizontal (pullback H η (t,x))=pullback (fun y ↦ H (t,y)) η x := by
  have hslice : mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ × V) (fun y : V ↦ (t,y)) x=
      ContinuousLinearMap.inr ℝ ℝ V := by
    rw [mfderiv_eq_fderiv,(slice_hasFDeriv t x).fderiv]
    rfl
  have hd := mfderiv_comp x hH (slice_hasFDeriv t x).differentiableAt.mdifferentiableAt
  rw [hslice] at hd
  ext v
  simp only [horizontal_apply,pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) (fun y ↦ H (t,y)) x=_ from hd]
  rfl

def operator (H : ℝ × V → M) (η : Section (E := E) (M := M) (p+1)) (a b : ℝ) :
    V → V [⋀^Fin p]→L[ℝ] ℂ := cylinderIntegral (pullback H η) a b

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {Ω : Set (ℝ × V)} (hΩ : IsOpen Ω) {U : Set V} (hU : IsOpen U) {a b : ℝ}
    {H : ℝ × V → M} (hH : ContMDiffOn 𝓘(ℝ,ℝ × V) 𝓘(ℝ,E) ∞ H Ω)
    (hrect : uIcc a b ×ˢ U ⊆ Ω)

include A hΩ hU hH hrect in
theorem operator_smooth (η : Section (E := E) (M := M) (p+1))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    ContDiffOn ℝ ∞ (operator H η a b) U :=
  cylinderIntegral_smooth hU (pullback_smooth A H η hΩ hH hη) hrect

include hΩ hH hrect in
theorem operator_d_eq_cylinder (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    {x : V} (hx : x ∈ U) :
    operator H (d A η) a b x=cylinderIntegral (extDeriv (pullback H η)) a b x := by
  unfold operator cylinderIntegral parameterIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg timeContraction (pullback_d A H η hΩ hH hη (hrect ⟨ht,hx⟩)).symm

include hΩ hU hH hrect in
theorem homotopy_formula (η : Section (E := E) (M := M) (p+1))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    {x : V} (hx : x ∈ U) :
    operator H (d A η) a b x+extDeriv (operator H η a b) x=
      pullback (fun y ↦ H (b,y)) η x-pullback (fun y ↦ H (a,y)) η x := by
  rw [operator_d_eq_cylinder A hΩ hH hrect η hη hx]
  have he := cylinder_homotopy hΩ hU (pullback_smooth A H η hΩ hH hη) hrect hx
  rw [horizontal_pullback_slice H η
      ((hH.contMDiffAt (hΩ.mem_nhds (hrect ⟨right_mem_uIcc,hx⟩))).mdifferentiableAt (by simp)),
    horizontal_pullback_slice H η
      ((hH.contMDiffAt (hΩ.mem_nhds (hrect ⟨left_mem_uIcc,hx⟩))).mdifferentiableAt (by simp))] at he
  exact he

include hΩ hH hrect in
theorem homotopy_zero (η : Section (E := E) (M := M) 0)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    {x : V} (hx : x ∈ U) :
    operator H (d A η) a b x=
      pullback (fun y ↦ H (b,y)) η x-pullback (fun y ↦ H (a,y)) η x := by
  rw [operator_d_eq_cylinder A hΩ hH hrect η hη hx]
  have he := cylinder_homotopy_zero hΩ (pullback_smooth A H η hΩ hH hη) hrect hx
  rw [horizontal_pullback_slice H η
      ((hH.contMDiffAt (hΩ.mem_nhds (hrect ⟨right_mem_uIcc,hx⟩))).mdifferentiableAt (by simp)),
    horizontal_pullback_slice H η
      ((hH.contMDiffAt (hΩ.mem_nhds (hrect ⟨left_mem_uIcc,hx⟩))).mdifferentiableAt (by simp))] at he
  exact he

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem operator_zero (H : ℝ × V → M) (a b : ℝ) :
    operator H (0 : Section (E := E) (M := M) (p+1)) a b=0 := by
  funext x
  change (∫ t in a..b,timeContraction (pullback H 0 (t,x)))=0
  have hz (t : ℝ) : pullback H (0 : Section (E := E) (M := M) (p+1)) (t,x)=0 := by ext v; rfl
  simp only [hz,map_zero,intervalIntegral.integral_zero]

end ANNS.ManifoldTargetHomotopy
