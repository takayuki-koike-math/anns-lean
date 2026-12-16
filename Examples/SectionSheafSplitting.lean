import ANNS.ChapterII.BundleSheafHom

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.BundleSections
open Bundle Filter Topology
open scoped Manifold ContDiff

variable {S : TopCat.{0}} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    {q : ∀ x, V x →L[ℂ] W x}

-- The categorical epimorphism criterion has a pointwise converse.
example (h : Continuous (Splitting.bundleMap F G q)) :
    Epi (compatible_continuous h).map ↔ ∀ x, Function.Surjective (q x) :=
  (compatible_continuous h).epi_iff continuous_framed continuous_framed

-- Recover a right inverse using only the actual cohomological lifting theorem.
example [T2Space S] [ParacompactSpace S]
    (h : Continuous (Splitting.bundleMap F G q)) (hs : ∀ x, Function.Surjective (q x)) :
    ∃ s : (x : S) → W x →L[ℂ] V x, Continuous (Splitting.bundleMap G F s) ∧
      Function.RightInverse (Splitting.bundleMap G F s) (Splitting.bundleMap F G q) ∧
      ∀ x, IsCompl (q x).toLinearMap.ker (s x).toLinearMap.range :=
  proposition_3_108_i h hs

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)]
    [VectorBundle ℝ G W]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

-- Every morphism of section sheaves comes from a unique smooth bundle map.
example : ((smoothSections F V H).sheaf ⟶ (smoothSections G W H).sheaf) ≃
    {s : ∀ x, V x →L[ℂ] W x //
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (Splitting.bundleMap F G s)} :=
  smoothHomEquiv
