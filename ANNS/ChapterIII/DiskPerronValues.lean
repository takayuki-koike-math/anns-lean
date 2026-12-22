module

public import ANNS.ChapterIII.DiskContinuousGerms

/-! # ANNS III.2.88. The lower semicontinuous Perron envelope and compact minorants. -/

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

def values (K : Set (H n)) (h : H n → ℝ) (x : H n) :=
  (fun u : H n → ℝ => u x) '' {u | Allowed K h u}

def perron (K : Set (H n)) (h : H n → ℝ) (x : H n) : ℝ :=
  sSup (values K h x)

theorem values_nonempty (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (x : H n) : (values K h x).Nonempty := by
  obtain ⟨u,hu⟩ := allowed_exists hk hh
  exact ⟨u x,u,hu,rfl⟩

theorem values_bound (hx : x ∈ K) : h x ∈ upperBounds (values K h x) := by
  rintro _ ⟨u,hu,rfl⟩
  exact (hu x hx).2.le

theorem Allowed.le_perron (hu : Allowed K h u) (hx : x ∈ K) : u x ≤ perron K h x :=
  le_csSup ⟨h x,values_bound hx⟩ ⟨u,hu,rfl⟩

theorem perron_le (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) : perron K h x ≤ h x :=
  csSup_le (values_nonempty hk hh x) (fun _ ha => values_bound hx ha)

theorem perron_gt (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hb : b < perron K h x) : ∃ u, Allowed K h u ∧ b < u x := by
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_lt_csSup (values_nonempty hk hh x) hb
  exact ⟨u,hu,he⟩

theorem perron_lower (hk : IsCompact K) (hh : LowerSemicontinuousOn h K) :
    LowerSemicontinuousOn (perron K h) K := by
  intro x hx b hb
  obtain ⟨u,hu,he⟩ := perron_gt hk hh hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hu x hx).1.cont (Ioi_mem_nhds he))] with z hz hz'
  exact lt_of_lt_of_le hz' (hu.le_perron hz)

theorem compact_below (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hw : IsCompact W) (hi : W ⊆ K) (hu : UpperSemicontinuousOn u W)
    (hl : ∀ z ∈ W, u z < perron K h z) :
    ∃ v, Allowed K h v ∧ ∀ z ∈ W, u z < v z := by
  refine hw.induction_on (p := fun A => ∃ v, Allowed K h v ∧ ∀ z ∈ A, u z < v z) ?_ ?_ ?_ ?_
  · obtain ⟨v,hv⟩ := allowed_exists hk hh
    exact ⟨v,hv,by simp⟩
  · rintro _ _ hi ⟨v,hv,h⟩
    exact ⟨v,hv,fun _ hz => h _ (hi hz)⟩
  · rintro _ _ ⟨v,hv,h⟩ ⟨w,hw,h'⟩
    refine ⟨_,hv.max hw,?_⟩
    rintro z (hz|hz)
    · exact (h z hz).trans_le (le_max_left _ _)
    · exact (h' z hz).trans_le (le_max_right _ _)
  intro x hx
  obtain ⟨v,hv,he⟩ := perron_gt hk hh (hl x hx)
  obtain ⟨a,ha,ha'⟩ := exists_between he
  refine ⟨{z | u z < v z},?_,v,hv,fun _ hz => hz⟩
  filter_upwards [hu x hx a ha,mem_nhdsWithin_of_mem_nhds
    ((hv _ (hi hx)).1.cont (Ioi_mem_nhds ha'))] with z hz hz' using hz.trans hz'

end ANNS.ChapterIII.DiskExtension
