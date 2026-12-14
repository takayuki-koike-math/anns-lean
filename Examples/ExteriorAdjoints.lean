module

import ANNS.ChapterI.RegularCurrentConnection
import ANNS.ChapterI.ManifoldBoundaryChartStokes

/-! Public-use examples for arbitrary-degree integration by parts and global
Stokes. The connection is a general primal bundle connection atlas. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory TopologicalSpace Bundle
open scoped ContDiff Manifold
open ANNS ANNS.ExteriorFormalAdjoint ANNS.BundleConnection

section Bundle
variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space p q) M]
    [IsManifold 𝓘(ℝ,Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space p q)]
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) B)
    (Γ : PrimalAtlas A)
    (α : Primal.Section (E := Space p q) (B := B) p)
    (β : ANNS.BundleConnection.Section (E := Space p q) (B := B) q)
    (hα : ∀ j,ContDiffOn ℝ ∞ (Primal.coordinate A α j) (A.chart j).target)
    (hβ : ∀ j,ContDiffOn ℝ ∞ (coordinate A β j) (A.chart j).target)
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : Compacts M)
    (hK : ∀ x ∉ K,β x=0)

-- Actual global operators and intrinsic form integrals; only β is compact.
example :
    A.coefficientCover.formIntegral (leftBasis p q) (Primal.sectionD A Γ α) β volume O K=
      (-1 : ℂ)^(p+1)*A.coefficientCover.formIntegral (rightBasis p q) α
        (sectionD A (dualAtlas A Γ) β) volume O K :=
  connection_formal_adjoint A Γ α β hα hβ O K hK
end Bundle

section Stokes
open ANNS.ManifoldExteriorDerivative ANNS.BoxFormStokes
variable {n : ℕ} {M I : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (c : I → OpenPartialHomeomorph M (Model n)) (O : OrientedAtlasIntegral.OrientedCover c)
    (K : Compacts M) (η : ANNS.ManifoldExteriorDerivative.Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (ANNS.ManifoldExteriorDerivative.coordinate (c i) η) (c i).target)
    (hs : ∀ x ∉ K,η x=0)

-- Any oriented smooth cover: the partition is constructed internally.
example : OrientedAtlasIntegral.integral c volume O K (derivativeCoefficients c η)=0 :=
  manifold_compact_stokes c O K η hη hs
end Stokes

section Boundary
open ANNS.BoxFormStokes
variable {n : ℕ} (i : Fin (n+1)) (η : Model n → Form n) {U K : Set (Model n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U) (hs : ∀ x ∈ U,x ∉ K → η x=0)

-- Local boundary chart; neither the form nor its smoothness is extended by a premise.
example :
    (∫ x in U ∩ halfSpace i,extDeriv η x (frame n))=
      -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},faceCoefficient n i (η (i.insertNth 0 y))) :=
  local_halfSpace_stokes i η hU hK hKU hη hs
end Boundary
