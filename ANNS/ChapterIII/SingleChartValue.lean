module

public import ANNS.ChapterIII.RegularSingleChart

/-! # ANNS III.2.100. Evaluating the cycle with a single parameter chart containing the whole compact fiber support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (y : s.domain.space) {u : H n → WithBot ℝ}

variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

theorem single_chart_value (W : Window h a q Ω U)
    (hs : (s.overWindow h a q W : Set s.domain.space) ⊆ (coord b y).source)
    {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    s.current h a b C K f = ∫ z in (coord b y).target,s.density h a b C f.val y z := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  let L := s.overWindow h a q W
  obtain ⟨P,_⟩ := partition_nonnegative (E := Model p) L.isCompact
    (U := fun _ : Unit ↦ (coord b y).source)
    (fun _ ↦ (coord b y).open_source) (fun _ hz ↦ mem_iUnion.mpr ⟨(),hs hz⟩)
  let Q : s.Weights b L := {
    Index := P.Index
    finite := inferInstance
    chart := fun _ ↦ y
    weight := P.weight
    compact := P.compact
    subordinate := P.subordinate
    sum_eq_one := P.sum_eq_one }
  rw [s.extension_sum h a b C K q W he Q]
  let ρ := s.density h a b C f.val y
  let d (i : Q.Index) (z : Model p) := Q.weight i ((coord b y).symm z) • ρ z
  have hi (i) : IntegrableOn (d i) (coord b y).target MeasureTheory.volume :=
    s.weighted_integrable h a b C f.val L Q i
  change (∑ i : Q.Index, ∫ z in (coord b y).target,d i z) = _
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (coord b y).open_target.measurableSet] with z hz
  change (∑ i : Q.Index, Q.weight i ((coord b y).symm z) • ρ z) = ρ z
  rw [← Finset.sum_smul]
  by_cases ht : (coord b y).symm z ∈ L
  · rw [Q.sum_eq_one _ ht,one_smul]
  have hz' : ρ z = 0 := s.extension_supported h a b C K q W he y z hz ht
  rw [hz',smul_zero]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
