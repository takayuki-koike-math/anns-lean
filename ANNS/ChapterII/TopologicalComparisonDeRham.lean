module

public import ANNS.ChapterII.TopologicalComparisonGlobal
public import ANNS.ChapterI.NativeScalarOpenComparison

/-! # ANNS II.3.82–83. Native periods, good covers and parallel frames

For a simply connected open subset one may choose a parallel frame of
the restricted flat bundle. The resulting component comparison uses the
actual period map and the constant sheaf, with no global assumption on
the holonomy of the ambient bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison
open Comparison

variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {ι : Type} {U : ι → Opens M}

def example_3_82_good (hu : iSup U = ⊤) (h : Good U) (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Hc (GX M ℂ) U n :=
  (ANNS.Hypersurface.globalOrdinary E n).toAddEquiv.trans (singularToCech hu h ℂ n).toAddEquiv

theorem example_3_82_good_period (hu : iSup U = ⊤) (h : Good U) (n : ℕ)
    (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    proposition_3_81_good hu h ℂ n (example_3_82_good E hu h n x) =
      ANNS.Hypersurface.globalOrdinary E n x :=
  (singularToCech hu h ℂ n).symm_apply_apply _

def example_3_82_sheaf (h : Good U) (hl : Leray (GX M ℂ) U) (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Hs (GX M ℂ) n :=
  (ANNS.Hypersurface.globalOrdinary E n).toAddEquiv.trans (sheafToSingular h hl n).symm

def example_3_82_global (h : Good U) (hl : Leray (GX M ℂ) U) (n : ℕ) :
    ANNS.Hypersurface.H E (⊤ : Opens M) n ≃+ Global (GX M ℂ) n :=
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  (ANNS.Hypersurface.globalOrdinary E n).toAddEquiv.trans (globalToSingular h hl n).symm

theorem example_3_82_global_leg (h : Good U) (hl : Leray (GX M ℂ) U) (n : ℕ)
    (x : ANNS.Hypersurface.H E (⊤ : Opens M) n) :
    leg (GX M ℂ).obj n hl.1 (example_3_82_good E hl.1 h n x) = example_3_82_global E h hl n x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  apply (globalToSingular h hl n).injective
  rw [globalToSingular_leg,example_3_82_good_period]
  exact ((globalToSingular h hl n).apply_symm_apply _).symm

variable {J B : Type} [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (W : Opens M) [SimplyConnectedSpace W] {V : ι → Opens (TopCat.of W)}

def example_3_83_frame (hu : iSup V = ⊤) (h : Good V) (n : ℕ) :
    NativeOpenFlat.Cohomology c hc A W n ≃+
      (Fin r → Hc (GX (TopCat.of W) ℂ) V n) :=
  (NativeOpenFlat.parallelScalarCohomologyEquiv c hc A W n).toAddEquiv.trans
    (AddEquiv.piCongrRight (fun _ : Fin r ↦
      (ANNS.AlgebraicTopology.singularFunctionCohomologyEquiv W ℂ n).toAddEquiv.trans
        (singularToCech hu h ℂ n).toAddEquiv))

def example_3_83_frame_sheaf (h : Good V) (hl : Leray (GX (TopCat.of W) ℂ) V) (n : ℕ) :
    NativeOpenFlat.Cohomology c hc A W n ≃+
      (Fin r → Hs (GX (TopCat.of W) ℂ) n) :=
  (NativeOpenFlat.parallelScalarCohomologyEquiv c hc A W n).toAddEquiv.trans
    (AddEquiv.piCongrRight (fun _ : Fin r ↦
      (ANNS.AlgebraicTopology.singularFunctionCohomologyEquiv W ℂ n).toAddEquiv.trans
        (sheafToSingular h hl n).symm))

end ANNS.ChapterII.OrderedCech.TopologicalComparison
