module

public import ANNS.ChapterIII.CurveAmbientForm
public import ANNS.ChapterIII.PairedLebesgue

/-! # ANNS III.2.142, (198)–(199). Pairing the real-coordinate density with a continuous chart weight -/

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
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry.Integration.Restriction HodgeVolume Atlas.Paired
open ANNS.OrientedAtlasIntegral
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure p} (G : Fundamental.Metric b) (v : (line A).RealForms ⊤ k)

theorem weight_chart (y : X) (w : X → ℝ) (hw : Continuous w)
    (hs : tsupport w ⊆ (coord b y).source)
    (ρ : Model p → ℂ) (hρ : ∀ z ∈ (coord b y).target,ρ z =
      2^p * Bidegree.density p (coeff (b.admitted y) v (Atlas.Paired.join p z))) :
    chartIntegral (coord b y) MeasureTheory.volume ρ w =
    ∫ x,w x • Hodge.value G ((line A).asBase v) x ∂dV G := by
  let f := Hodge.value G ((line A).asBase v)
  have hf : Continuous (fun x => w x • f x) := hw.smul (value_continuous G _)
  rw [Atlas.Paired.source] at hs
  have hz (x : X) (hx : x ∉ (b.coord y).source) : w x • f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]
  have he : MeasurableEmbedding (Atlas.Paired.join p) :=
    (Atlas.Paired.join p).toHomeomorph.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_source G (b.admitted y)
    hf.stronglyMeasurable,← (paired_lebesgue p).setIntegral_preimage_emb he,
    chartIntegral,Atlas.Paired.target]
  apply setIntegral_congr_fun ((b.coord y).open_target.measurableSet.preimage he.measurable)
  intro z h
  have ht : z ∈ (coord b y).target := by rwa [Atlas.Paired.target]
  have h' : Atlas.Paired.join p z ∈ (full (b.admitted y)).domain := ⟨h,(b.coord y).map_target h⟩
  dsimp only
  rw [hρ _ ht,mul_smul_comm]
  have eq := cancel_volume G ((line A).asBase v) ⟨full (b.admitted y),le_top⟩ h'
  exact congrArg (w ((coord b y).symm z) • ·) eq.symm


end ANNS.ChapterIII.ComplexGeometry.CurveMass