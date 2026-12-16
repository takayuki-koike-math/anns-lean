import ANNS.ChapterII.BundleBaseChangeContinuousMap
import ANNS.ChapterII.BundleBaseChangeSmoothMap
import ANNS.ChapterII.BundleBaseChangeForgetMap
import ANNS.ChapterII.BundleBaseChangeContinuousHom
import ANNS.ChapterII.BundleBaseChangeSmoothHom

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Bundle Ringed Ringed.Modules Ringed.BundleSections
open scoped Manifold ContDiff Ringed.BundleBaseChange

variable {S T : TopCat.{0}} (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : T → Type) [∀ y, AddCommGroup (V y)] [∀ y, TopologicalSpace (V y)]
    [∀ y, Module ℂ (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [FiniteDimensional ℂ F]

-- The underlying bundle need not be trivial. Neither base needs a compactness hypothesis.
example (f : C(S,T)) :
    (inverse (BundleBaseChange.ringHom (BundleBaseChange.Continuous.morphism f))).obj
      (continuousSections F V).sheaf ≅ (continuousSections F (f *ᵖ V)).sheaf :=
  BundleBaseChange.Continuous.iso F V f

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V]
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E T]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]

example (f : ContMDiffMap 𝓘(ℝ,H) 𝓘(ℝ,E) S T ∞) :
    (inverse (BundleBaseChange.ringHom (BundleBaseChange.Smooth.morphism f))).obj
      (smoothSections F V E).sheaf ≅ (smoothSections F (f *ᵖ V) H).sheaf :=
  BundleBaseChange.Smooth.iso F V f

-- Here the base map is the identity and only the scalar sheaf changes.
example :
    (inverse (GeometricPic.Smooth.inclusion E T)).obj (smoothSections F V E).sheaf ≅
      (continuousSections F V).sheaf :=
  BundleBaseChange.Forget.iso F V E

example (a : (smoothSections F V E).sheaf ⟶ (smoothSections F V E).sheaf)
    (x : T) (v : V x) :
    Framed.family continuous_framed (BundleBaseChange.Forget.onMap F V E F V a) x v =
      Framed.family smooth_framed a x v :=
  BundleBaseChange.Forget.onMap_apply F V E F V a x v
