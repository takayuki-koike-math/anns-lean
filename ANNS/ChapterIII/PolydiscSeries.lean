module

public import ANNS.ChapterIII.PolydiscBound

/-! # ANNS III.1.23. Absolute summation over multi-indices and local uniform convergence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 365000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]
variable {D : Set (W ι)} {x : W ι} {R s : ι → ℝ} {f : W ι → ℂ}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ} {c : (ι → ℕ) → ℂ}

def term (c : (ι → ℕ) → ℂ) (a : ι → ℕ) (w : W ι) := c a * mono a w

def Expands (f : W ι → ℂ) (c : (ι → ℕ) → ℂ) (D : Set (W ι)) : Prop :=
  (∀ w ∈ D, Summable (fun a ↦ ‖term c a w‖) ∧ HasSum (fun a ↦ term c a w) (f w)) ∧
  TendstoLocallyUniformlyOn (fun T : Finset (ι → ℕ) ↦ fun w ↦ ∑ a ∈ T, term c a w) f atTop D

theorem radial_blocks (hP : HasFPowerSeriesAt f P 0) (hf : AnalyticOnNhd ℂ f (closedPolydisc R))
    (hx : x ∈ closedPolydisc R) : HasSum (fun k ↦ block (coefficients P) k x) (f x) := by
  obtain ⟨G,p,hG,hp,hs,_⟩ := radial_series hP (u := fun _ : Unit ↦ x)
    continuous_const (fun z hz _ ↦ hf _ (smul_mem_closedPolydisc hx hz))
  have hh := (ContinuousMap.evalCLM ℂ () : C(Unit,ℂ) →L[ℂ] ℂ).hasSum hs
  change HasSum (fun n ↦ p n ()) (G ()) at hh
  simpa only [hG,hp,block_coefficients] using hh

theorem box_expansion (hP : HasFPowerSeriesAt f P 0)
    (hf : AnalyticOnNhd ℂ f (closedPolydisc R)) (hs : ∀ i, 0 ≤ s i) (hR : ∀ i, s i < R i) :
    (∀ z ∈ closedPolydisc s, Summable (fun a ↦ ‖term (coefficients P) a z‖) ∧
      HasSum (fun a ↦ term (coefficients P) a z) (f z)) ∧
    TendstoUniformlyOn (fun T : Finset (ι → ℕ) ↦ fun z ↦ ∑ a ∈ T, term (coefficients P) a z)
      f atTop (closedPolydisc s) := by
  have hpos (i) : 0 < R i := lt_of_le_of_lt (hs i) (hR i)
  obtain ⟨C,_,hh⟩ := coeff_bound hP (fun i ↦ (hpos i).le) hf
  let u (a : ι → ℕ) := C * ∏ i, (s i / R i)^a i
  have hu : Summable u := (summable_geometric_multi (q := fun i ↦ s i / R i)
    (fun i ↦ div_nonneg (hs i) (hpos i).le)
    (fun i ↦ (div_lt_one (hpos i)).mpr (hR i))).mul_left C
  have hfu (a) (z) (hz : z ∈ closedPolydisc s) : ‖term (coefficients P) a z‖ ≤ u a :=
    majorant hpos hs hh a z hz
  have ha (z) (hz : z ∈ closedPolydisc s) : Summable (fun a ↦ ‖term (coefficients P) a z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ hfu a z hz) hu
  have he (z) (hz : z ∈ closedPolydisc s) : HasSum (fun a ↦ term (coefficients P) a z) (f z) :=
    hasSum_from_blocks (w := z) (ha z hz).of_norm
      (radial_blocks hP hf (fun i ↦ (hz i).trans (hR i).le))
  refine ⟨fun z hz ↦ ⟨ha z hz,he z hz⟩,?_⟩
  intro V hV
  filter_upwards [tendstoUniformlyOn_tsum hu hfu V hV] with T hT z hz
  rw [← (he z hz).tsum_eq]
  exact hT z hz

theorem expands_on_solid (ho : IsOpen D) (hD : Solid D) (hf : AnalyticOnNhd ℂ f D)
    (hP : HasFPowerSeriesAt f P 0) : Expands f (coefficients P) D := by
  have localBox (x) (hx : x ∈ D) :
      ∃ s R : ι → ℝ, x ∈ polydisc s ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, s i < R i) ∧ closedPolydisc R ⊆ D := by
    obtain ⟨R,hR,hRD⟩ := exists_box ho hD hx
    choose s hxs hsR using fun i ↦ exists_between (hR i)
    exact ⟨s,R,hxs,fun i ↦ (norm_nonneg _).trans (hxs i).le,hsR,hRD⟩
  constructor
  · intro z hz
    obtain ⟨s,R,hz',hs,hR,hsub⟩ := localBox z hz
    exact (box_expansion hP (hf.mono hsub) hs hR).1 z (fun i ↦ (hz' i).le)
  · intro V hV z hz
    obtain ⟨s,R,hz',hs,hR,hsub⟩ := localBox z hz
    exact ⟨closedPolydisc s,mem_nhdsWithin_of_mem_nhds
      (mem_of_superset ((polydisc_open s).mem_nhds hz') fun _ h i ↦ (h i).le),
      (box_expansion hP (hf.mono hsub) hs hR).2 V hV⟩

theorem remark_1_23 (hR : ∀ i, 0 < R i) (hf : AnalyticOnNhd ℂ f (polydisc R)) :
    ∃ c, Expands f c (polydisc R) := by
  have h0 : (0 : W ι) ∈ polydisc R := fun i ↦ by simp [hR i]
  obtain ⟨P,hP⟩ := hf 0 h0
  exact ⟨_,expands_on_solid (polydisc_open R) (solid_polydisc R) hf hP⟩

end ANNS.ChapterIII.PowerSeries
