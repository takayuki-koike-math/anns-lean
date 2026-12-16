module

public import ANNS.ChapterII.LocalDRIntegration
public import ANNS.ChapterII.LocalDRDualTerm

/-! # ANNS II.3.65, II.3.73. Γc of the current resolution computes the geometric current cohomology of Chapter I. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

abbrev fullComplex := FlatBundleCurrents.compactGeometricComplex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n
abbrev CompactGeometric (q : ℕ) :=
  FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n q

def restrictionEquiv (q : ℕ) :
    (fullComplex c hc A).X q ≃ₗ[ℂ] (currents c hc A).Compact q :=
  DualComplex.term A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n q (currentWeights c hc A q)

theorem restrictionEquiv_d (q : ℕ) (T : (fullComplex c hc A).X q) :
    restrictionEquiv c hc A (q+1) (IntegerCochain.d (fullComplex c hc A) q T) =
      (currents c hc A).δc q (restrictionEquiv c hc A q T) :=
  Subtype.ext (IntegerCochain.map_d (DualComplex.restrictMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n) q T)

def compactCurrentComparison (q : ℕ) :
    CompactGeometric c hc A q ≃ₗ[ℂ] (currents c hc A).CompactCohomology q := by
  let : Subsingleton ((fullComplex c hc A).X (-1)) :=
    DualComplex.below A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n (by simp)
  let L := fullComplex c hc A
  let D := currents c hc A
  exact (IntegerCochain.homologyEquiv L q).trans
    (@NonnegativeCohomology.cohomologyEquiv
      (fun p ↦ ↥(L.X p)) (fun p ↦ ↥(D.Compact p))
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (IntegerCochain.d L) (IntegerCochain.d_square L) D.δc D.sqc
      (restrictionEquiv c hc A) (restrictionEquiv_d c hc A) q)

/-- Compactly supported sheaf cohomology to the signed current cohomology
formed from the continuous duals of all smooth tests. -/
def example_3_73_currents (q : ℕ) :
    (Hc M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] CompactGeometric c hc A q :=
  (supportedCurrent c hc A O K q).trans (compactCurrentComparison c hc A q).symm

end ANNS.ChapterII.LocalDeRham
