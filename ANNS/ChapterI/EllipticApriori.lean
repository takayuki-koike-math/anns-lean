module

public import ANNS.ChapterI.EllipticBundleLocalization
public import ANNS.ChapterI.SobolevCompactRemainder

/-! # ANNS I.8.29 — global elliptic estimate on an arbitrary complex bundle

All positive orders and nonnegative Sobolev exponents are included.
Only real-covector ellipticity is imposed on the principal symbol.
The proof uses a subordinate partition and compactness to remove the
penultimate order. No orientation or global frame is needed.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [CompactSpace M]

/-- ANNS I.8.29, including nonscalar and variable leading terms. -/
theorem elliptic_smoothEstimate (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    C.SmoothEstimateAt P Q k := by
  obtain ⟨R,hR⟩ := C.elliptic_partition P Q hm h
  apply C.smoothEstimate_of_penultimate P Q hm k
  intro f hf hg
  have hf' := C.sobolev_null_change P R _ hf
  have hg' := C.sobolev_null_change P R _ hg
  apply C.sobolev_null_change R P
  apply C.sobolev_null_of_jets R
  intro i b p hp α
  by_cases hl : p ≤ k+m-1
  · exact C.sobolev_null_jet R hf' i b hl α
  obtain ⟨j,he,hs,_,_,hd⟩ := hR i
  exact C.elliptic_chart_null P R Q hf hg' i j he hs hd (by omega) α b

theorem elliptic_apriori (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : C.compatible, ‖C.sobolevInclusion P (k+m) s‖ ≤
      c * (‖C.sobolevInclusion P k (Q.map s)‖ + ‖C.sobolevInclusion P k s‖) :=
  C.elliptic_smoothEstimate P Q hm h k

theorem elliptic_apriori_completed (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : C.SobolevSpace P (k+m), ‖v‖ ≤
      c * (‖C.differentialSobolev P Q k v‖ + ‖C.sobolevLower P (Nat.le_add_right k m) v‖) := by
  obtain ⟨c,hc,he⟩ := C.elliptic_apriori P Q hm h k
  exact ⟨c,hc,C.differentialEstimate_extend P Q k he⟩

theorem elliptic_realization_closed (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    (C.differentialRealization P Q k).IsClosed := by
  obtain ⟨c,hc,he⟩ := C.elliptic_apriori P Q hm h k
  exact C.differentialRealization_closed_of_estimate P Q k hc.le he

end ANNS.SmoothBundle.CoordinateCover
