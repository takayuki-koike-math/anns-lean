module

public import ANNS.ChapterI.GreeneLineLaplacian

/-! # ANNS I.8.66 — the trivial flat complex line formulation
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
open ManifoldZeroCohomology
variable {F G : M → ℂ}
variable [T2Space M] [SecondCountableTopology M]

variable (n) in
/-- A real-valued smooth function in the Hodge kernel of the trivial flat
complex line, with the unit metric, on every adapted coordinate cover. -/
def Harmonic (f : M → ℝ) : Prop :=
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun x : M ↦ TangentSpace 𝓘(ℝ,Chart n) x) :=
    Beltrami.metric_continuous n M
  ∃ hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f, Nonempty (Centers n M) ∧
    ∀ A : Centers n M,realForm A hf ∈ LinearMap.ker
      (Hodge.laplacian (geometry A) (connection A) 0).map

theorem harmonic_scalar :
    Harmonic n f ↔ ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f ∧ Beltrami.lap n f = 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : IsContinuousRiemannianBundle (Chart n) (fun x : M ↦ TangentSpace 𝓘(ℝ,Chart n) x) :=
    Beltrami.metric_continuous n M
  constructor
  · rintro ⟨hf,⟨A⟩,h⟩
    exact ⟨hf,(harmonic_iff A hf).mp (h A)⟩
  · rintro ⟨hf,h⟩
    exact ⟨hf,SmoothBundle.nonempty_adaptedCenters (E := Chart n) (Fin 1 → ℂ) (Line M),
      fun A ↦ (harmonic_iff A hf).mpr h⟩

open SimplicialStars Stars
open scoped Classical
variable [PreconnectedSpace M] [NoncompactSpace M]
    {α : Type*} {P : PreAbstractSimplicialComplex α}

/-- The triangulation variant. The topology enters only through the compact cover. -/
theorem embedding_of_triangulation (hn : 2 ≤ n) (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (subdivision P)) (hl : LocallyFinite (closedFaceIn (subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,Harmonic n (fun x ↦ f x i) := by
  obtain ⟨f,hp,he,hf⟩ := Beltrami.embedding hn hp e hl
  exact ⟨f,hp,he,fun i ↦ harmonic_scalar.mpr (hf i)⟩


end FlatLine

end ANNS.GreeneWu
