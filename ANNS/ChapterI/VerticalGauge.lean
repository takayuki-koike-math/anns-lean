module

public import ANNS.ChapterI.FlatMapSection
public import ANNS.ChapterI.LocalFlatGauge

/-! # I.8.42. Vertical comparison between two parallel gauges. -/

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

def slice (M : Type*) [TopologicalSpace M] (a : T) : C(M,T × M) :=
  ⟨Prod.mk a,continuous_const.prodMk continuous_id⟩

def strip (T : Type*) [TopologicalSpace T] (U : Opens M) : Opens (T × M) := pre (projection T M) U

variable (g : d.LocalFlatGauge (strip T U)) (k : d.LocalFlatGauge (strip T V))

def multiplier (z : T × M) := g.gauge (d.cover z).choose z

theorem multiplier_eq {z : T × M} (hu : z.2 ∈ U) {i : ι} (hi : z ∈ d.U i) :
    g.gauge i z=multiplier g z*d.transition (d.cover z).choose i z :=
  (g.transition _ _ _ hu (d.cover z).choose_spec hi).symm

theorem gauge_constant {z : T × M} (hu : z.2 ∈ U) {i : ι} (hi : z ∈ d.U i) :
    ∀ᶠ w in 𝓝 z,g.gauge i w=g.gauge i z := by
  have h : z ∈ (strip T U : Set (T × M)) ∩ d.U i := ⟨hu,hi⟩
  rw [← map_nhds_subtypeVal_eq_nhds h (((strip T U).isOpen.inter (d.isOpen_U i)).mem_nhds h)]
  exact (g.locally_constant i).eventually_eq ⟨z,h⟩

theorem gauge_ratio {z : T × M} (hu : z.2 ∈ U) (hv : z.2 ∈ V) :
    ∀ᶠ w in 𝓝 z,multiplier g w*(multiplier k w)⁻¹=multiplier g z*(multiplier k z)⁻¹ := by
  let i := (d.cover z).choose
  have hi := (d.cover z).choose_spec
  filter_upwards [gauge_constant g hu hi,gauge_constant k hv hi,(d.isOpen_U i).eventually_mem hi,
    (strip T U).isOpen.eventually_mem (show z ∈ strip T U from hu),
    (strip T V).isOpen.eventually_mem (show z ∈ strip T V from hv)] with w hg hk hw hu' hv'
  change _=g.gauge i z*(k.gauge i z)⁻¹
  rw [← hg,← hk,multiplier_eq g (z:=w) hu' hw,multiplier_eq k (z:=w) hv' hw]
  group

def passage (a : T) (z : T × M) := (multiplier g z)⁻¹ * multiplier g (a,z.2)

theorem passage_equal [PreconnectedSpace T] (a : T) {z : T × M} (hu : z.2 ∈ U)
    (hv : z.2 ∈ V) : passage g a z=passage k a z := by
  let R := fun t : T ↦ multiplier g (t,z.2)*(multiplier k (t,z.2))⁻¹
  have hr : IsLocallyConstant R := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact ((continuous_id.prodMk (continuous_const (y:=z.2))).tendsto t).eventually
      (gauge_ratio g k (z:=(t,z.2)) hu hv)
  have h : multiplier g (a,z.2)*(multiplier k (a,z.2))⁻¹=
      multiplier g z*(multiplier k z)⁻¹ := hr.apply_eq_of_preconnectedSpace a z.1
  unfold passage
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h]
  group

end ANNS.FlatMaps
