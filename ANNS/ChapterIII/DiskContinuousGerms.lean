module

public import ANNS.ChapterIII.DiskContactComparison

/-! # ANNS III.2.88. Continuous plurisubharmonic germs below an obstacle. -/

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

/-- A real continuous plurisubharmonic germ in the ambient vector space. -/
def CPS (u : H n → ℝ) (x : H n) : Prop :=
  PS (Plane.ofReal u) x ∧ ∀ᶠ z in 𝓝 x, ContinuousAt u z

theorem CPS.cont (hu : CPS u x) : ContinuousAt u x :=
  hu.2.self_of_nhds

theorem CPS.of_open (ho : IsOpen U) (hx : x ∈ U)
    (hp : Psh U (Plane.ofReal u)) (hc : ContinuousOn u U) : CPS u x :=
  ⟨⟨U,ho,hx,hp⟩,(ho.eventually_mem hx).mono fun _ hz =>
    hc.continuousAt (ho.mem_nhds hz)⟩

theorem CPS.near (hu : CPS u x) : ∀ᶠ z in 𝓝 x, CPS u z := by
  obtain ⟨⟨D,ho,hx,hp⟩,hc⟩ := hu
  filter_upwards [ho.eventually_mem hx,hc.eventually_nhds] with z hz hz'
  exact ⟨⟨D,ho,hz,hp⟩,hz'⟩

theorem CPS.congr (hu : CPS u x) (he : u =ᶠ[𝓝 x] v) : CPS v x := by
  refine ⟨hu.1.congr ?_,?_⟩
  · filter_upwards [he] with z hz
    simp [Plane.ofReal,hz]
  filter_upwards [hu.2,he.eventually_nhds] with z hz hez using hz.congr hez

theorem CPS.max (hu : CPS u x) (hv : CPS v x) : CPS (u ⊔ v) x := by
  refine ⟨(hu.1.max hv.1).congr ?_,?_⟩
  · apply Eventually.of_forall
    intro z
    exact (WithBot.coe_max (u z) (v z)).symm
  filter_upwards [hu.2,hv.2] with z hz hz' using hz.max hz'

theorem CPS.add (hu : CPS u x) (hv : CPS v x) : CPS (u + v) x := by
  refine ⟨hu.1.add hv.1,?_⟩
  filter_upwards [hu.2,hv.2] with z hz hz' using hz.add hz'

theorem CPS.mul (hu : CPS u x) (ht : 0 < t) : CPS (fun z => t * u z) x := by
  refine ⟨hu.1.scale_pos ht,?_⟩
  filter_upwards [hu.2] with z hz using continuousAt_const.mul hz

theorem cps_const (x : H n) (b : ℝ) : CPS (fun _ => b) x :=
  ⟨ps_const _ _,Eventually.of_forall fun _ => continuousAt_const⟩

theorem cps_open (hu : ∀ z ∈ K, CPS u z) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ Psh U (Plane.ofReal u) ∧ ContinuousOn u U := by
  let U := {z | CPS u z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz => CPS.near hz
  exact ⟨U,ho,fun _ hz => hu _ hz,locality (fun _ hz => (show CPS u _ from hz).1),
    fun _ hz => (CPS.cont hz).continuousWithinAt⟩

def Allowed (K : Set (H n)) (h u : H n → ℝ) : Prop :=
  ∀ z ∈ K, CPS u z ∧ u z < h z

theorem Allowed.max (hu : Allowed K h u) (hv : Allowed K h v) :
    Allowed K h (u ⊔ v) :=
  fun _ hz => ⟨(hu _ hz).1.max (hv _ hz).1,max_lt (hu _ hz).2 (hv _ hz).2⟩

theorem allowed_exists (hk : IsCompact K) (hh : LowerSemicontinuousOn h K) :
    ∃ u : H n → ℝ, Allowed K h u := by
  obtain ⟨b,hb⟩ := hh.bddBelow_of_isCompact hk
  exact ⟨fun _ => b-1,fun _ hz => ⟨cps_const _ _,
    (sub_lt_self _ zero_lt_one).trans_le (hb (mem_image_of_mem _ hz))⟩⟩

end ANNS.ChapterIII.DiskExtension

