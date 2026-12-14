module

public import ANNS.ChapterI.VerticalGauge

/-! # I.8.42. Canonical parallel identification along the time variable. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData CousinData.Cocycle LinearOpenPresheaf
variable {ι T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [Group G] [TopologicalSpace G] {d : Cocycle ι (T × M) G} {U V : Opens M}

variable (d) (hd : d.IsFlat) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [LocallyPathConnectedSpace T] [ContractibleSpace T]

include hd E in
theorem passage_exists (a : T) (z : T × M) : ∃ h : G,
    ∀ U : Opens M,z.2 ∈ U → ∀ g : d.LocalFlatGauge (strip T U),h=passage g a z := by
  obtain ⟨W,hw,hw'⟩ := contractible_patch (E:=E) z.2
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : LocallyPathConnectedSpace (strip T W) := (strip T W).isOpen.locallyPathConnectedSpace
  let : ContractibleSpace (strip T W) := (preProduct T W).contractibleSpace
  let g := d.localFlatGauge (strip T W) hd
  exact ⟨passage g a z,fun _ hu k ↦ passage_equal g k a hw hu⟩

def transport (a : T) (z : T × M) : G := (passage_exists d hd E a z).choose

theorem transport_eq (a : T) {z : T × M} (hu : z.2 ∈ U) (g : d.LocalFlatGauge (strip T U)) :
    transport d hd E a z=passage g a z :=
  (passage_exists d hd E a z).choose_spec U hu g

include hd E in
theorem gauge_near (y : M) : ∃ U : Opens M,y ∈ U ∧ Nonempty (d.LocalFlatGauge (strip T U)) := by
  obtain ⟨W,hw,hw'⟩ := contractible_patch (E:=E) y
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : LocallyPathConnectedSpace (strip T W) := (strip T W).isOpen.locallyPathConnectedSpace
  let : ContractibleSpace (strip T W) := (preProduct T W).contractibleSpace
  exact ⟨W,hw,⟨d.localFlatGauge (strip T W) hd⟩⟩

theorem transport_start (a : T) (y : M) : transport d hd E a (a,y)=1 := by
  obtain ⟨W,h,⟨g⟩⟩ := gauge_near d hd E y
  rw [transport_eq d hd E a (z:=(a,y)) h g,passage]
  exact inv_mul_cancel _

theorem transport_chart (a : T) {z : T × M} (hu : z.2 ∈ U) (g : d.LocalFlatGauge (strip T U))
    {i j : ι} (hi : (a,z.2) ∈ d.U i) (hj : z ∈ d.U j) :
    change (d.pullback (slice M a)) d Prod.snd (transport d hd E a) i j z=
      (g.gauge j z)⁻¹*g.gauge i (a,z.2) := by
  rw [multiplier_eq g hu hj,multiplier_eq g (z:=(a,z.2)) hu hi]
  unfold change
  rw [transport_eq d hd E a hu g]
  change d.transition j (d.cover z).choose z * passage g a z *
    d.transition (d.cover (a,z.2)).choose i (a,z.2)=_
  rw [d.transition_inverse _ _ (d.cover z).choose_spec hj,passage]
  group

def vertical (a : T) : Along (d.pullback (slice M a)) d Prod.snd where
  val := transport d hd E a
  parallel i j z hi hj := by
    obtain ⟨W,hw,⟨g⟩⟩ := gauge_near d hd E z.2
    have hb : (a,z.2) ∈ d.U i := hi
    let b : T × M → T × M := fun w ↦ (a,w.2)
    have h : Continuous b := continuous_const.prodMk continuous_snd
    rw [transport_chart d hd E a hw g hb hj]
    filter_upwards [(strip T W).isOpen.eventually_mem (show z ∈ strip T W from hw),
      (d.isOpen_U j).eventually_mem hj,(h.tendsto z).eventually ((d.isOpen_U i).eventually_mem hb),
      gauge_constant g hw hj,(h.tendsto z).eventually (gauge_constant g (z:=(a,z.2)) hw hb)]
      with w hw' h₁ h₂ h₃ h₄
    rw [transport_chart d hd E a (z:=w) hw' g (i:=i) h₂ h₁,h₃]
    exact congrArg ((g.gauge j z)⁻¹ * ·) h₄

end ANNS.FlatMaps
