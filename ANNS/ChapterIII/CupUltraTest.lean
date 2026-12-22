module

public import ANNS.ChapterIII.CupActiveTuple

/-! # Compactness test for small configurations -/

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


/-- It suffices to exclude counterexamples along vanishing sequences
equipped with ultrafilters. -/
theorem eventually_of_ultra {T : ℝ → Type} (Good : ∀ t, T t → Prop)
    (H : ∀ (l : Ultrafilter ℕ) (t : ℕ → ℝ), Tendsto t (l : Filter ℕ) (𝓝 0) →
      ∀ B : ∀ i, T (t i), (∀ i, ¬ Good (t i) (B i)) → False) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : T t, Good t b := by
  by_contra hn
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), ¬ ∀ b : T t, Good t b := not_eventually.mp hn
  obtain ⟨t,ht,hm⟩ := exists_seq_forall_of_frequently hf
  choose B hB using fun i => not_forall.mp (hm i)
  exact H (Ultrafilter.of atTop) t
    ((ht.mono_left (Ultrafilter.of_le _)).mono_right nhdsWithin_le_nhds) B hB

theorem new_label {I J : Type} [Finite J] {v w : J → I}
    (hv : Injective v) (hw : Injective w) (hne : range v ≠ range w) :
    ∃ k, ∀ j, v j ≠ w k := by
  by_contra! h
  apply hne
  symm
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨k,rfl⟩
    exact h k
  · rw [Set.ncard_range_of_injective hv, Set.ncard_range_of_injective hw]
  · exact Set.finite_range _

end ANNS.ChapterIII.IntersectionCup
