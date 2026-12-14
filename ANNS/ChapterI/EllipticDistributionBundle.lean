module

public import ANNS.ChapterI.EllipticDistributionEmbedding
public import ANNS.ChapterI.EllipticDistributionClassical
public import ANNS.ChapterI.IntrinsicEllipticCharts

/-! # ANNS I.8.40 — smoothness of distributional sections for an elliptic operator

On the actual smooth bundle the solution agrees with a unique smooth section and satisfies the original differential equation pointwise. No compactness, boundary conditions, metric, orientation or prior Sobolev order is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

variable {m : ℕ} (Q : C.DifferentialOperator m)
    (T : C.DistributionSection) (s : C.compatible)

theorem distribution_action_smooth_iff (u : C.compatible) :
    C.DistributionAction Q (C.asDistribution u) s ↔ Q.map u = s := by
  have he (j : C.Index) := classical_distribution_iff (C.chart j).open_target
    (A := Q.coefficients j) (Q.smooth j)
    (fun a ↦ (u.val j a).property.1) (C.represents_asDistribution u j)
    (g := fun a y ↦ C.coordinateValue s j y a) (fun a ↦ (s.val j a).property.1)
  constructor
  · intro h
    apply Subtype.ext
    funext j a
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ (C.chart j).target
    · exact (congrFun (Q.expression u j y hy) a).trans ((he j).mp (h j) a hy)
    · rw [((Q.map u).val j a).property.2 y hy,(s.val j a).property.2 y hy]
  · rintro rfl j
    apply (he j).mpr
    intro a y hy
    exact (congrFun (Q.expression u j y hy) a).symm

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem elliptic_distribution_regular (h : C.IsElliptic Q) (he : C.DistributionAction Q T s) :
    ∃! u : C.compatible,T = C.asDistribution u ∧ Q.map u = s := by
  choose v hs ht using fun j ↦ distribution_chart (C.chart j).open_target
    (Ω := C.distributionDomain j) (T := T.coeff j) Subset.rfl
    (A := Q.coefficients j) (fun _ hy ↦ C.ellipticAt_chart Q h j hy)
    (Q.smooth j) (g := fun a y ↦ C.coordinateValue s j y a)
    (fun a ↦ (s.val j a).property.1) (he j)
  obtain ⟨u,hu⟩ := C.glue_distribution hs ht
  have hT := (C.represents_iff_distribution_eq T u).mp hu
  refine ⟨u,⟨hT,?_⟩,fun w hw ↦ C.asDistribution_injective (hw.1.symm.trans hT)⟩
  rw [hT] at he
  exact (C.distribution_action_smooth_iff Q s u).mp he

/-- A zero distributional residual gives a classical smooth kernel element. -/
theorem elliptic_distribution_kernel (h : C.IsElliptic Q) (he : C.DistributionAction Q T 0) :
    ∃! u : C.compatible,T = C.asDistribution u ∧ u ∈ LinearMap.ker Q.map :=
  C.elliptic_distribution_regular Q T 0 h he

end ANNS.SmoothBundle.CoordinateCover
