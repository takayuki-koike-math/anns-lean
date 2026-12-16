module

public import ANNS.ChapterII.GoodParallelColumns

/-! # II.3.83. Comparison on any triangulation for a possibly nontrivial flat bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison

open TopologicalComparison ANNS.SimplicialStars
variable [T2Space M] [SigmaCompactSpace M]

variable {κ : Type} (T : Triangulation M κ)

include T in
theorem leray_of_triangulation (hu : iSup U = ⊤) (h : Good U) :
    Leray (sheaf c hc A) U := by
  let : MetrizableSpace M := LineClass.metric_of_triangulation T
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  refine ⟨hu,?_⟩
  intro q t ht n hn
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    have : ContractibleSpace (meet U t) := h.contractible_meet q t ht
    exact rigid_open_positive _ _ (flat_rigid c hc A _)
      (goodRefinements_of_triangulation_open T _) n

theorem stars_leray : Leray (sheaf c hc A) (stars T) :=
  leray_of_triangulation c hc A (stars T) T (stars_cover T) (stars_good T)

def example_3_83_stars (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Hc (sheaf c hc A) (stars T) n :=
  goodComparison c hc A (stars T) (stars_good T).contractible_meet (stars_cover T) n

def example_3_83 (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Hs (sheaf c hc A) n :=
  (example_3_83_stars c hc A T n).trans (AddEquiv.ofBijective (kappa _ n (stars_cover T))
    (leray_bijective (stars_leray c hc A T) n))

def example_3_83_cech (n : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A n ≃+ Global (sheaf c hc A) n := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (example_3_83 c hc A T n).trans
    (AddEquiv.ofBijective (globalMap (sheaf c hc A) n).hom (global_bijective _ n)).symm

theorem example_3_83_compare (n : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A n) :
    globalMap (sheaf c hc A) n (example_3_83_cech c hc A T n x) = example_3_83 c hc A T n x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (AddEquiv.ofBijective (globalMap (sheaf c hc A) n).hom (global_bijective _ n)).apply_symm_apply _

theorem example_3_83_leg (n : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A n) :
    leg (sheaf c hc A).obj n (stars_cover T) (example_3_83_stars c hc A T n x) =
      example_3_83_cech c hc A T n x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  apply (global_bijective (sheaf c hc A) n).1
  rw [global_apply,example_3_83_compare]
  rfl

end ANNS.ChapterII.OrderedCech.Parallel
