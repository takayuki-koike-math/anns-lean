module

public import ANNS.ChapterIII.RealLaplaceTranspose

/-! # ANNS III.2.114. Weyl’s lemma from local elliptic regularity I.8.40 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions

variable {D : Opens (Chart n)} {T : LocalDistribution D} {a : Chart n}

theorem lap_equation (h : ∀ φ,T (lapTest φ) = 0) :
    DistributionEquation D (lap n) (fun _ ↦ T) (fun _ _ ↦ 0) := by
  intro K hk hK ψ hf hs
  let φ : Space D := ⟨ψ 0,hf _,hK.of_isClosed_subset (isClosed_tsupport _) (hs _),
    (hs _).trans hk⟩
  have he : ψ = fun _ ↦ ⇑φ := funext fun i ↦ congrArg ψ (Subsingleton.elim i 0)
  rw [he,Fintype.sum_unique,Fintype.sum_unique]
  change distributionValue T (transposeSystem (lap n) (fun _ ↦ ⇑φ) 0) =
    densityPair (fun _ ↦ 0) φ
  rw [lap_test_eq,distributionValue_test,h]
  simp [densityPair]

/-- Weyl's lemma for the scalar Laplacian, including the zero-dimensional case. -/
theorem weyl (h : ∀ φ,T (lapTest φ) = 0) (ha : a ∈ D) :
    ∃ W : Opens (Chart n),a ∈ W ∧ W ≤ D ∧ ∃ u : Chart n → ℂ, ContDiff ℝ ∞ u ∧
      ∀ φ : Space D,tsupport φ ⊆ W → T φ = ∫ y,u y * φ y := by
  obtain ⟨V,hV,hv,hd,b,hb,hr⟩ := regular_distribution D.isOpen ha (Subset.refl _)
    (lap_elliptic a) (lap_smooth _) (fun _ ↦ contDiffOn_const) (lap_equation h)
  refine ⟨⟨V,hV⟩,hv,hd,b 0,hb 0,fun φ hs ↦ ?_⟩
  rw [← distributionValue_test]
  exact hr 0 φ φ.contDiff φ.hasCompactSupport hs

end ANNS.ChapterIII.LocalDolbeault
