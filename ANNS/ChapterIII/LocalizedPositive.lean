module

public import ANNS.ChapterIII.LocalizedBidegree


/-! # ANNS III.2.103, 118. Positivity survives passage from manifold tests to varying matrices of rows -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold



namespace Localized
open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents
open Bidegree.Frame Bidegree.Frame.Localization
open scoped TensorProduct ComplexConjugate
set_option maxRecDepth 4096

variable (b : R.space) {Ω Ω' : Opens (H n)} (i : Ω ≤ Lelong.domain h a b)

open Plurisubharmonic.Representation
open Bidegree (StrongAt SmoothRows rowTest rowTest_apply)
variable {h a C K} {T₀ : Current h a C K}

theorem strong_row {M : H n → Matrix (Fin p) (Fin n) ℂ} (hM : SmoothRows Ω M)
    {φ : Bidegree.Test Ω} (hφ : ∀ z,0 ≤ φ z) :
    Strong h a C p (extend h a C K b i (p*2) (rowTest hM φ)).val := by
  intro x
  by_cases hx : x ∈ (a.coord b).source
  · let z := a.coord b x
    let η := rowTest hM φ
    let f := extend h a C K b i (p*2) η
    have he : localForm h a C f.val b z = realTest (p*2) z η :=
      extend_on h a C K b i _ _ ((a.coord b).map_source hx)
    by_cases hz : z ∈ Ω
    · change localForm h a C f.val b z = realize _ (ev z (rowTest hM φ)) at he
      rw [← include_ev,rowTest_apply hM φ hz] at he
      exact point_strong_of_chart h a C hx (strong_smul (hφ z) (test_strong (M z))) he
    · change localForm h a C f.val b z = realize _ (ev z η) at he
      rw [ev_zero η hz] at he
      exact point_strong_of_chart h a C hx (strong_zero _ _) he
  exact ⟨0,strong_zero _ _,(extend_off h a C K b i _ _ hx).trans (map_zero _).symm⟩

theorem read_positive (ht : Siu.Positive h a C K T₀) :
    Localization.Positive (read h a C K b i T₀) := by
  intro M hM ψ hψ
  have hs := strong_row (C := C) (K := K) b i hM (complexify_nonneg hψ)
  change 0 ≤ ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _)
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n)) (ht.positive _ hs)

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
