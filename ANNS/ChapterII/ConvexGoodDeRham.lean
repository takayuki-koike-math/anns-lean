module

public import ANNS.ChapterII.ConvexGoodComparison
public import ANNS.ChapterII.ConvexGoodCharts
public import ANNS.ChapterII.TopologicalComparisonDeRham

/-! # ANNS II.3.82. The de Rham, singular, global Čech and sheaf isomorphisms

We identify the maps at the level of representatives on the star cover
and on every refinement. The de Rham side is the actual period map of I.8.54.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

open scoped ContDiff Manifold
open ANNS.SimplicialStars

variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {ι J : Type} {U : J → Opens M}

variable (T : Triangulation M ι)

def example_3_82 (n : ℕ) : ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Hs (GX M ℂ) n :=
  example_3_82_sheaf E (stars_good T) (stars_leray T ℂ) n

def example_3_82_cech (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Global (GX M ℂ) n :=
  example_3_82_global E (stars_good T) (stars_leray T ℂ) n

theorem example_3_82_period (n : ℕ) (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    proposition_3_81_sheaf T ℂ n (example_3_82 E T n x) =
      ANNS.Hypersurface.globalOrdinary E n x :=
  (proposition_3_81_sheaf T ℂ n).apply_symm_apply _

theorem example_3_82_cech_period (n : ℕ) (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    proposition_3_81 T ℂ n (example_3_82_cech E T n x) =
      ANNS.Hypersurface.globalOrdinary E n x :=
  (proposition_3_81 T ℂ n).apply_symm_apply _

theorem example_3_82_compare (n : ℕ) (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    globalMap (GX M ℂ) n (example_3_82_cech E T n x) = example_3_82 E T n x := by
  apply (proposition_3_81_sheaf T ℂ n).injective
  exact (example_3_82_cech_period E T n x).trans (example_3_82_period E T n x).symm

theorem example_3_82_stars (n : ℕ) (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    leg (GX M ℂ).obj n (stars_cover T)
      (example_3_82_good E (stars_cover T) (stars_good T) n x) = example_3_82_cech E T n x :=
  example_3_82_global_leg E (stars_good T) (stars_leray T ℂ) n x

theorem example_3_82_refinement (hu : iSup U = ⊤) (r : Refinement (stars T) U)
    (n : ℕ) (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    leg (GX M ℂ).obj n hu (onH (GX M ℂ).obj r n
      (example_3_82_good E (stars_cover T) (stars_good T) n x)) =
      example_3_82_cech E T n x :=
  (leg_apply (GX M ℂ) n (stars_cover T) hu r _).trans (example_3_82_stars E T n x)

def example_3_82_of_triangulable (h : Triangulable M) (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Hs (GX M ℂ) n :=
  example_3_82 E h.choose_spec.some n

def example_3_82_of_chart_cover (hu : iSup U = ⊤) (h : Good U)
    (hc : ∀ i, ∃ e : OpenPartialHomeomorph M E, sets U i ⊆ e.source) (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Hs (GX M ℂ) n :=
  example_3_82_sheaf E h (leray_of_chart_cover ℂ hu h hc) n

end ANNS.ChapterII.OrderedCech.TopologicalComparison
