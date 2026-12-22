module

public import ANNS.ChapterIII.CupSampleLimit

/-! # Coincident signed combinations of two limiting configurations -/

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


namespace Sample
open NetPacking
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ} {δ : ℝ} {S : Set E}
    (B : ∀ i, Sample S p δ (t i)) {a b : ι → E}
    {v w : ι → Fin (p+1) → E} {u z : Fin (p+1) → E} {e : E}

omit [FiniteDimensional ℝ E] in
theorem shifted (hw : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (w i j) - b i))
      (l : Filter ι) (𝓝 (z j)))
    (he : Tendsto (fun i => (t i)⁻¹ • (b i - a i)) (l : Filter ι) (𝓝 e)) :
    ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (w i j) - a i))
      (l : Filter ι) (𝓝 (z j + e)) := by
  intro j
  exact ((hw j).add he).congr fun i => by simp only [← smul_add,sub_add_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem shifted_back (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - a i))
      (l : Filter ι) (𝓝 (u j)))
    (he : Tendsto (fun i => (t i)⁻¹ • (b i - a i)) (l : Filter ι) (𝓝 e)) :
    ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - b i))
      (l : Filter ι) (𝓝 (u j - e)) := by
  intro j
  exact ((hu j).sub he).congr fun i => by simp only [← smul_sub,sub_sub_sub_cancel_right]

/-- After translating both local frames to the same origin, the only
collision with signs inherited from two interiors has zero coefficients. -/
theorem zero_for_pair (ht0 : Tendsto t (l : Filter ι) (𝓝 0)) (hδ : 0 < δ)
    (hv : ∀ᶠ i in (l : Filter ι), Injective (v i) ∧ ∀ j, (B i).Active (a i) (v i j))
    (hw : ∀ᶠ i in (l : Filter ι), Injective (w i) ∧ ∀ j, (B i).Active (b i) (w i j))
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - a i)) (l : Filter ι) (𝓝 (u j)))
    (hz : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (w i j) - b i)) (l : Filter ι) (𝓝 (z j)))
    (he : Tendsto (fun i => (t i)⁻¹ • (b i - a i)) (l : Filter ι) (𝓝 e))
    (D : E →L[ℝ] E) (hrank : Module.finrank ℝ (LinearMap.range D.toLinearMap) ≤ p)
    (hfix : ∀ j, D (u j) = u j) (hfixz : ∀ j, D (z j + e) = z j + e)
    {c d : Fin (p+1) → ℝ} (hsum : ∑ i, c i = ∑ j, d j)
    (hvec : ∑ i, c i • u i = ∑ j, d j • (z j + e)) (hd : ∀ k, 0 ≤ d k)
    (hshared : ∀ k, (∀ᶠ i in (l : Filter ι), ∃ j, v i j = w i k) → d k = 0)
    (hnew : ∀ j, (∀ᶠ i in (l : Filter ι), ∀ k, v i j ≠ w i k) → 0 ≤ c j) :
    c = 0 ∧ d = 0 := by
  obtain ⟨hn,hl⟩ := active_limit B ht0 hδ hv hu
  have hn' := (active_limit B ht0 hδ hw hz).1
  have hz' := shifted B (w := w) hz he
  have hu' := shifted_back B (v := v) hu he
  have hw' (k) : ∀ᶠ i in (l : Filter ι), w i k ∈ (B i).P :=
    hw.mono fun _ h => (h.2 k).1
  have hv' (j) : ∀ᶠ i in (l : Filter ι), v i j ∈ (B i).P :=
    hv.mono fun _ h => (h.2 j).1
  have cross (k) : ‖u 0‖ ≤ ‖z k + e‖ :=
    active_limit_le B ht0 hv hu (hw' k) (hz' k)
  have back (j) : ‖z 0‖ ≤ ‖u j - e‖ :=
    active_limit_le B ht0 hw hz (hv' j) (hu' j)
  have tie (k) (hk : ‖z k + e‖ = ‖u 0‖) : d k = 0 := by
    apply hshared
    by_contra h
    have hne : ∀ᶠ i in (l : Filter ι), w i k ∉ range (v i) :=
      Ultrafilter.eventually_not.mpr h
    exact (active_limit_lt B ht0 hδ hv hu (hw' k) (hz' k) hne D hrank hfix
      (hfixz k)).ne hk.symm
  have plus (j) : ‖u j - e‖ = ‖z 0‖ ∨ 0 ≤ c j := by
    refine or_iff_not_imp_left.mpr fun h => hnew j (eventually_all.mpr fun k => ?_)
    apply Ultrafilter.eventually_not.mpr
    intro h'
    have eq : u j - e = z k := tendsto_nhds_unique_of_frequently_eq (hu' j) (hz k)
      (h'.mono fun i hi => by rw [hi]).frequently
    exact h (eq ▸ hn' k)
  obtain ⟨hc,hd'⟩ := coeff_zero_two_spheres (a := (0:E)) (b := e) (u := u)
    (v := fun k => z k + e) (r := ‖u 0‖) (R := ‖z 0‖)
    (by simpa only [sub_zero] using hn) (by simpa only [sub_zero] using cross) back
    (by simpa only [add_sub_cancel_right] using hn') (by simpa only [sub_zero] using tie)
    hd hsum hvec plus (linearIndependent_sphere_differences hn hl)
  exact ⟨funext hc,funext hd'⟩

end Sample

end ANNS.ChapterIII.IntersectionCup
