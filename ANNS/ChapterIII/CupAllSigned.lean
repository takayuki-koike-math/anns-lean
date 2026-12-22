module

public import ANNS.ChapterIII.CupUltraTest
public import ANNS.ChapterIII.CupActiveOrientation

/-! # Uniform orientation of the finite family -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E) {δ : ℝ}

theorem all_signed [CompactSpace M] (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B : Sample (range R.emb) (2*n) δ t, R.AllSigned B := by
  apply eventually_of_ultra
  intro l t ht0 B bad
  unfold AllSigned at bad
  choose v hv using fun i => not_forall.mp (bad i)
  have hy := fun i => not_imp.mp (hv i)
  choose a ha h using fun i => (hy i).1.2
  obtain ⟨i,hi⟩ := (R.active_eventually_signed (v := v) ht0 B ha h hδ
    (fun i => (hy i).1.1)).exists
  exact (hy i).2 hi

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
