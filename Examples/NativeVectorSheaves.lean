import ANNS.ChapterII.GeometricDescentNativeClassification
import ANNS.ChapterII.GeometricDescentHom

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.RankDescent Ringed.BundleSections
open Ringed.GeometricDescent Ringed.InternalHom
open CousinData.Vector (Model)
open Bundle
open scoped Manifold ContDiff
variable {S : TopCat.{0}} {r s : ℕ}

-- The usual classification of continuous complex bundles, with I.7.35's equivalence relation.
example (S : TopCat.{0}) (r : ℕ) :
    RankDescent.Classes (space (Functions.continuous S)) r ≃ CousinData.Vector.Classes S r :=
  GeometricDescent.Continuous.bundleEquiv S r

-- For the sheaf of sections of a given bundle, the class is the class of that same bundle.
example (V : S → Type) [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace (Model r) V)]
    [FiberBundle (Model r) V] [VectorBundle ℂ (Model r) V] :
    GeometricDescent.Continuous.bundleEquiv S r
      (ofModule (GeometricDescent.Continuous.nativeCharts r V).frames.rank) = nativeClass r V :=
  GeometricDescent.Continuous.bundleEquiv_native _ _

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    {M N : Modules.Mod (space (smoothRing H S))}

-- Reconstruct a smooth bundle and an isomorphism of sheaves, from the rank alone.
example (h : Rank M r) :
    M ≅ (smoothSections (Model r) (Fiber (Frames.ofRank h).transition) H).sheaf :=
  Smooth.ofRank h

-- Every morphism is realized, even if its rank jumps.
example (b : Frames M r) (d : Frames N s) :
    (M ⟶ N) ≃ {q : ∀ x, Fiber b.transition x →L[ℂ] Fiber d.transition x //
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,Model r)) (𝓘(ℝ,H).prod 𝓘(ℝ,Model s)) ∞
        (Splitting.bundleMap (Model r) (Model s) q)} :=
  Smooth.homEquiv b d

-- The matrix on an overlap is literally the section matrix evaluated at x.
example (b : Frames M r) (d : Frames N s) (u : M ⟶ N)
    (p : b.I × d.I) (x : b.common d p) (v : Fiber b.transition x.val) :
    read d.transition p.2 x.val ((Smooth.homEquiv b d u).val x.val v) =
      (fiberMatrix b d u p x).mulVec (read b.transition p.1 x.val v) :=
  Smooth.homEquiv_matrix b d u p x v

-- The same regular-cocycle statement applies to the sheaf of holomorphic functions on Ω ⊆ ℂ.
example (Ω : Opens ℂ) (r : ℕ) :
    RankDescent.Classes (space (Functions.holomorphic Ω)) r ≃
      RegularClasses (holomorphic_local Ω) r :=
  holomorphicClassification Ω r
