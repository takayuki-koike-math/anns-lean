module

public import ANNS.ChapterIII.LocalizedPositive


/-! # ANNS III.2.103, 118. Comparison with the exterior derivative on the manifold, including zero-dimensional tests -/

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

open Bidegree (onTests Field action)
variable {h a C K b} {T₀ : Current h a C K} {d : ℕ}

theorem realizes (η : Tests Ω) :
    Extension h a C K b η (extend h a C K b i d η) :=
  ofTest_field h a C K b i d η

theorem eq_extend {η : Tests Ω} {f : Source.Test h a C K d}
    (hf : Extension h a C K b η f) :
    f = extend h a C K b i d η := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  apply Subtype.ext
  apply scalarForm_injective C
  exact Eq.trans hf (ofTest_field h a C K b i d η).symm

theorem extend_d (η : Tests Ω) (d : ℕ) :
    letI := h.hausdorff
    letI := a.charted
    letI := a.real ∞
    testDCLM C K (extend h a C K b i d η) =
      extend h a C K b i (d+1) (onTests Ω .hol η + onTests Ω .anti η) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  apply eq_extend
  obtain ⟨hk,ht⟩ := support_form (d := d) η
  have hw := ChartTest.testD_extend (a.coord b) (a.orientedCover.smooth b)
    (form d η) C K (smooth η) (ht.trans i) hk _ (realizes i η)
  rw [form_d] at hw
  exact hw

theorem closed_action (T : StrongDual ℂ (Source.Test h a C K (d+1)))
    (hc : Closed h a C K (d+1) T) (η : Tests Ω) :
    T (extend h a C K b i (d+1) (onTests Ω .hol η + onTests Ω .anti η)) = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have hd : ∀ j,currentD (p := d) C K j T = 0 := hc
  have he := DFunLike.congr_fun (hd 1) (extend h a C K b i d η)
  rw [currentD_apply,extend_d] at he
  simpa using he

theorem stokes_zero {L : Tests Ω →ₗ[ℂ] ℂ} (ht : Bidimension 0 0 L) : Stokes L := by
  intro η
  rw [← Bidegree.component_expansion η,map_sum,map_sum,← Finset.sum_add_distrib,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨r,s,A,B,rfl⟩ := Bidegree.exterior_decode j
  rw [← Bidegree.monomial_basis,map_add]
  exact (congrArg₂ (· + ·)
    (ht (show (0,0) ≠ (r+1,s) by simp) _
      (Bidegree.hol_shift _ (Bidegree.pure_mem _ _ _)))
    (ht (show (0,0) ≠ (r,s+1) by simp) _
      (Bidegree.anti_shift _ (Bidegree.pure_mem _ _ _)))).trans (zero_add _)

theorem read_stokes (ht : Siu.Positive h a C K T₀) :
    Stokes (read h a C K b i T₀) := by
  have hd : Bidimension (n-1) (n-1) (read h a C K b i T₀) := read_type b i ht
  by_cases he : n-1 = 0
  · rw [he] at hd
    exact stokes_zero hd
  intro η
  change ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _) = 0
  have step (m : ℕ) (hm : 0 < m) (T : StrongDual ℂ (Source.Test h a C K m))
      (hc : Closed h a C K m T) :
      T (extend h a C K b i m (onTests Ω .hol η + onTests Ω .anti η)) = 0 := by
    cases m with
    | zero => omega
    | succ d => exact closed_action i T hc η
  exact mul_eq_zero_of_right _ (step ((n-1)*2) (by omega) T₀ ht.closed)

theorem read_components (hn : 0 < n) (ht : Siu.Positive h a C K T₀) :
    ∃ S, Plurisubharmonic.PotentialCurrent.ClosedPositive S ∧
      action Ω S = read h a C K b i T₀ :=
  components hn (read_type b i ht) (read_stokes i ht) (read_positive b i ht)

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
