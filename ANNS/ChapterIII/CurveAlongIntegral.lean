module

public import ANNS.ChapterIII.CurvePullDensity
public import ANNS.ChapterIII.CurveWeightIntegral

/-! # ANNS III.2.142, (198)–(199). The geometric integral and the ordinary integral on a compact source -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a))
    {Z : Set A.object.space} (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p)
    (v : (line A).RealForms ⊤ (p*2))

open ANNS.OrientedAtlasIntegral HodgeVolume

variable [CompactSpace s.domain.space] [MeasurableSpace s.domain.space] [BorelSpace s.domain.space]
    (G : Fundamental.Metric b)

theorem whole_value :
    s.value A.manifold (chartDim a) b C (ambientForm a C v) ⟨univ,isCompact_univ⟩ =
      Hodge.integral G ((line s.smooth.chart.atlas).asBase (pulled s v)) := by
  let _ := s.smooth.hausdorff
  let _ := charted b
  let L : Compacts s.domain.space := ⟨univ,isCompact_univ⟩
  obtain ⟨w,_⟩ := s.positive_weights b L
  let α := (line s.smooth.chart.atlas).asBase (pulled s v)
  have h (i : w.Index) : Integrable (fun x => w.weight i x • Hodge.value G α x) (dV G) :=
    ((w.weight i).property.continuous.smul (value_continuous G α)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_univ (fun _ h => (h trivial).elim))
  rw [s.value_sum A.manifold (chartDim a) b C (ambientForm a C v) L w
    (fun _ _ _ h => (h trivial).elim)]
  trans ∑ i : w.Index,∫ x,w.weight i x • Hodge.value G α x ∂dV G
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact weight_chart G (pulled s v) (w.chart i) (w.weight i)
      (w.weight i).property.continuous (w.subordinate i) _
      (fun _ hz => density_pull a C s b v _ hz)
  rw [← integral_finsetSum _ (fun i _ => h i)]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  change ∑ i : w.Index,w.weight i x • Hodge.value G α x = Hodge.value G α x
  rw [← Finset.sum_smul,w.sum_eq_one x (show x ∈ L from trivial),one_smul]

theorem along_integral (ha : AnalyticSubset A.object Z)
    (hc : IsCompact (supp A.manifold (chartDim a) C (ambientForm a C v) ∩ Z)) :
    s.along A.manifold (chartDim a) b C (ambientForm a C v) hc =
      Hodge.integral G ((line s.smooth.chart.atlas).asBase (pulled s v)) := by
  refine Eq.trans ?_ (whole_value a C s b v G)
  exact s.value_independent A.manifold (chartDim a) b C (ambientForm a C v)
    _ _ (s.trace_supported A.manifold (chartDim a) b C _ hc ha)
      (fun _ _ _ h => (h trivial).elim)


end ANNS.ChapterIII.ComplexGeometry.CurveMass