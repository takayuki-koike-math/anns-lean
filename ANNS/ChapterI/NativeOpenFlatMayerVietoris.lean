module

public import ANNS.ChapterI.NativeOpenFlatComplex
public import ANNS.ChapterI.NativeOpenMayerVietoris
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # I.8.53: the nontrivial flat-bundle Mayer-Vietoris short exact sequence

Every component is the actual restriction or difference map on native
bundle-valued forms. Exactness and the partition are proved, not inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U V : Opens M)

theorem shortComplex_shortExact : (shortComplex c hc A U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  refine { exact := ?_,mono_f := ?_,epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro α hα
    exact (show α ∈ (Open.diagonal A U V p).range from
      (Open.range_diagonal A U V p).symm ▸ hα)
  · exact (ModuleCat.mono_iff_injective _).mpr (Open.diagonal_injective A U V p)
  · exact (ModuleCat.epi_iff_surjective _).mpr (Open.difference_surjective A U V p)

def connecting (p : ℕ) : (complex c hc A (U ⊓ V)).homology p ⟶
    (complex c hc A (U ⊔ V)).homology (p+1) :=
  (shortComplex_shortExact c hc A U V).δ p (p+1) rfl

theorem connecting_naturality {U' V' : Opens M}
    (f : shortComplex c hc A U V ⟶ shortComplex c hc A U' V') (p : ℕ) :
    HomologicalComplex.homologyMap f.τ₃ p ≫ connecting c hc A U' V' p=
      connecting c hc A U V p ≫ HomologicalComplex.homologyMap f.τ₁ (p+1) :=
  (HomologicalComplex.HomologySequence.δ_naturality f (shortComplex_shortExact c hc A U V)
    (shortComplex_shortExact c hc A U' V') p (p+1) rfl).symm

def diagonalCohomology (p : ℕ) : (complex c hc A (U ⊔ V)).homology p ⟶
    (pairComplex c hc A U V).homology p := HomologicalComplex.homologyMap (diagonalMap c hc A U V) p

def differenceCohomology (p : ℕ) : (pairComplex c hc A U V).homology p ⟶
    (complex c hc A (U ⊓ V)).homology p := HomologicalComplex.homologyMap (differenceMap c hc A U V) p

omit [T2Space M] [SigmaCompactSpace M] in
theorem diagonal_zero_mono : Mono (diagonalCohomology c hc A U V 0) := by
  let : Mono ((diagonalMap c hc A U V).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr (Open.diagonal_injective A U V 0)
  apply HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (diagonalMap c hc A U V) 0
  intro i hi
  change i+1=0 at hi
  exact Nat.succ_ne_zero i hi

theorem connecting_diagonal (p : ℕ) : connecting c hc A U V p ≫ diagonalCohomology c hc A U V (p+1)=0 :=
  (shortComplex_shortExact c hc A U V).δ_comp p (p+1) rfl

theorem difference_connecting (p : ℕ) : differenceCohomology c hc A U V p ≫ connecting c hc A U V p=0 :=
  (shortComplex_shortExact c hc A U V).comp_δ p (p+1) rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem diagonal_difference (p : ℕ) :
    diagonalCohomology c hc A U V p ≫ differenceCohomology c hc A U V p=0 := by
  change HomologicalComplex.homologyMap (shortComplex c hc A U V).f p ≫
    HomologicalComplex.homologyMap (shortComplex c hc A U V).g p=0
  rw [← HomologicalComplex.homologyMap_comp,(shortComplex c hc A U V).zero,
    HomologicalComplex.homologyMap_zero]

theorem exact_at_union (p : ℕ) :
    (ShortComplex.mk _ _ (connecting_diagonal c hc A U V p)).Exact :=
  (shortComplex_shortExact c hc A U V).homology_exact₁ p (p+1) rfl

theorem exact_at_pair (p : ℕ) :
    (ShortComplex.mk _ _ (diagonal_difference c hc A U V p)).Exact :=
  (shortComplex_shortExact c hc A U V).homology_exact₂ p

theorem exact_at_intersection (p : ℕ) :
    (ShortComplex.mk _ _ (difference_connecting c hc A U V p)).Exact :=
  (shortComplex_shortExact c hc A U V).homology_exact₃ p (p+1) rfl

end ANNS.NativeOpenFlat
