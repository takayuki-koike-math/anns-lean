module

public import ANNS.ChapterIII.DiskModelApproximation

/-! # ANNS III.2.88. Extension across a singular analytic subset in any dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {F : ι → H n → ℂ} {A C : Set (H n)} {r a : ℝ}

omit [Fintype ι] in
theorem compact_cut (ha : IsCompact A) (hf : ∀ i, AnalyticOnNhd ℂ (F i) A)
    (he : ∀ z ∈ A, z ∈ Z ↔ ∀ i, F i z = 0) : IsCompact (Z ∩ A) := by
  apply ha.of_isClosed_subset _ inter_subset_right
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases hz' : z ∈ A
  · have hs : ¬∀ i, F i z = 0 := fun h => hz ⟨(he z hz').mpr h,hz'⟩
    obtain ⟨i,hi⟩ := not_forall.mp hs
    filter_upwards [((hf i z hz').continuousAt.eventually_ne hi)] with y hy h
    exact hy ((he y h.2).mp h.1 i)
  filter_upwards [ha.isClosed.isOpen_compl.mem_nhds hz'] with y hy h using hy h.2

theorem compact_model (ha : AnalyticSetAt Z p) :
    ∃ r : ℝ, 0 < r ∧ CompactModel (Z ∩ {z | distanceSq p z ≤ r})
      {z | distanceSq p z ≤ r} p r := by
  have he := Pieces.near_analytic ha
  obtain ⟨k,F,hF,h⟩ := ha
  obtain ⟨D,hD,ho,hp⟩ := _root_.mem_nhds_iff.mp (he.and
    (h.and (eventually_all.mpr (fun i => (hF i).eventually_analyticAt))))
  obtain ⟨R,hR,hi⟩ := small_ball ho hp
  let r := R / 2
  let A := {z | distanceSq p z ≤ r}
  have hu : A ⊆ D := fun _ hz => hi (lt_of_le_of_lt hz (half_lt_self hR))
  have hc : IsCompact A := compact_closed_ball _ _ (q_continuous _)
  have hf : ∀ i, AnalyticOnNhd ℂ (F i) D := fun i _ hz => (hD hz).2.2 i
  refine ⟨r,half_pos hR,hc,compact_cut hc (fun i => (hf i).mono hu)
    (fun _ hz => (hD (hu hz)).2.1),inter_subset_right,fun _ hz => hz.2,?_,?_⟩
  · intro z hz hl
    apply germ_congr (hD (hu hz.2)).1
    filter_upwards [(q_continuous p).continuousAt (Iio_mem_nhds hl)] with y hy
    exact ⟨fun h => ⟨h,le_of_lt hy⟩,fun h => h.1⟩
  apply barriers_of_equations hc inter_subset_right ho hu hf
  exact fun _ hz => ⟨fun h => (hD (hu hz)).2.1.mp h.1,
    fun h => ⟨(hD (hu hz)).2.1.mpr h,hz⟩⟩

/-- The ambient extension on a germ of an analytic subset. The pullback
hypothesis is expressed using real truncations in smooth coordinate domains. -/
theorem local_extension (ha : AnalyticSetAt Z p) (hf : Weak Z f) :
    ∃ g : H n → WithBot ℝ, PS g p ∧ ∀ᶠ z in 𝓝 p, z ∈ Z → g z = f z := by
  obtain ⟨r,hr,Hc⟩ := compact_model ha
  have ho : IsOpen (region p r) := isOpen_lt (q_continuous p) continuous_const
  have hp : p ∈ region p r := by show distanceSq p p < r; rwa [q_self]
  have hi : region p r ⊆ {z | distanceSq p z ≤ r} := fun z hz => (show distanceSq p z < r from hz).le
  obtain ⟨g,hg,he⟩ := Hc.extension (hf.mono inter_subset_left) ho hi
  exact ⟨g,⟨_,ho,hp,hg⟩,(ho.eventually_mem hp).mono fun _ hz h => he ⟨h,hi hz⟩⟩

end ANNS.ChapterIII.DiskExtension

