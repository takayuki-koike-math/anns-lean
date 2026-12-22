module

public import ANNS.ChapterII.FaceNeighborhoodStrong

/-! # Cofinal strong deformation retracts from a radial model

Shrink an arbitrary neighborhood by keeping exactly the points whose
entire radial segment stays in the neighborhood and the model chart.
This works without a uniform radius or a compact zero section.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Filter TopologicalSpace Topology
open scoped Classical unitInterval
namespace ANNS.ChapterIII.Triangulations

open ANNS.ChapterII.FaceNeighborhood

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {S : Set X}

structure Radial (S : Set X) (V : Type) [TopologicalSpace V] where
  chart : OpenPartialHomeomorph V X
  scale : I → V → V
  continuous : Continuous (fun p : I × V => scale p.1 p.2)
  one : ∀ v, scale 1 v = v
  mul : ∀ s t v, scale s (scale t v) = scale (s*t) v
  zero : ∀ v, chart (scale 0 v) ∈ S
  fixes : ∀ x ∈ S, ∃ v ∈ chart.source, chart v = x ∧ ∀ t, scale t v = v

namespace Radial

variable (r : Radial S V) {U : Set X}

def core (U : Set X) := {v | ∀ t, r.scale t v ∈ r.chart.source ∩ r.chart ⁻¹' U}

theorem core_open (hu : IsOpen U) : IsOpen (r.core U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have he : (univ : Set I) ×ˢ {z} ⊆
      (fun p : I × V => r.scale p.1 p.2) ⁻¹' (r.chart.source ∩ r.chart ⁻¹' U) := by
    rintro ⟨t,y⟩ ⟨_,h⟩
    have e : y = z := h
    subst y
    exact hz t
  have ho := r.chart.continuousOn.isOpen_inter_preimage r.chart.open_source hu
  obtain ⟨A,B,_,hb,ha,hz',h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage r.continuous) he
  exact mem_of_superset (hb.mem_nhds (hz' rfl)) (fun y hy t =>
    h (a := (t,y)) ⟨ha (mem_univ _),hy⟩)

theorem core_sub : r.core U ⊆ r.chart.source ∩ r.chart ⁻¹' U :=
  fun v hv => (r.one v) ▸ hv 1

theorem scale_core (t : I) {v : V} (hv : v ∈ r.core U) : r.scale t v ∈ r.core U := by
  intro u
  rw [r.mul]
  exact hv _

def neighborhood (U : Set X) := r.chart '' r.core U

theorem neighborhood_open (hu : IsOpen U) : IsOpen (r.neighborhood U) :=
  r.chart.isOpen_image_of_subset_source (r.core_open hu) (fun _ h => (r.core_sub h).1)

theorem neighborhood_sub : r.neighborhood U ⊆ U := by
  rintro _ ⟨v,hv,rfl⟩
  exact (r.core_sub hv).2

theorem contains (h : S ⊆ U) : S ⊆ r.neighborhood U := by
  intro x hx
  obtain ⟨v,hv,rfl,he⟩ := r.fixes x hx
  exact ⟨v,fun t => by rw [he]; exact ⟨hv,h hx⟩,rfl⟩

theorem back (x : r.neighborhood U) :
    x.val ∈ r.chart.target ∧ r.chart.symm x.val ∈ r.core U := by
  obtain ⟨v,hv,he⟩ := x.property
  have hm := (r.core_sub hv).1
  rw [← he,r.chart.left_inv hm]
  exact ⟨r.chart.map_source hm,hv⟩

def path (p : I × r.neighborhood U) : r.neighborhood U :=
  ⟨_,_,r.scale_core p.1 (r.back p.2).2,rfl⟩

theorem path_continuous : Continuous (r.path (U := U)) := by
  have hi : Continuous (fun p : I × r.neighborhood U => r.chart.symm p.2.val) :=
    r.chart.symm.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_snd)
      (fun p => (r.back p.2).1)
  have hs : Continuous (fun p : I × r.neighborhood U => r.scale p.1 (r.chart.symm p.2.val)) :=
    r.continuous.comp (continuous_fst.prodMk hi)
  exact (r.chart.continuousOn.comp_continuous hs
    (fun p => ((r.back p.2).2 p.1).1)).subtype_mk _

theorem path_one (x : r.neighborhood U) : r.path (1,x) = x := by
  apply Subtype.ext
  change r.chart (r.scale 1 (r.chart.symm x.val)) = x.val
  rw [r.one,r.chart.right_inv (r.back x).1]

theorem path_fixed (t : I) (x : r.neighborhood U) (hx : x.val ∈ S) : r.path (t,x) = x := by
  obtain ⟨v,hv,he,hv'⟩ := r.fixes x.val hx
  apply Subtype.ext
  change r.chart (r.scale t (r.chart.symm x.val)) = x.val
  rw [← he,r.chart.left_inv hv,hv']

def retract (U : Set X) : C(↥(r.neighborhood U),↥S) :=
  ⟨fun x => ⟨(r.path (0,x)).val,r.zero _⟩,
    (continuous_subtypeVal.comp (r.path_continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

def strong (h : S ⊆ U) : StrongRetraction S (r.neighborhood U) where
  subset := r.contains h
  retract := r.retract U
  fixed := by
    ext x
    exact congrArg (fun p : r.neighborhood U => p.val)
      (r.path_fixed 0 ⟨x.val,r.contains h x.property⟩ x.property)
  deformation := {
    toFun := r.path
    continuous_toFun := r.path_continuous
    map_zero_left := fun _ => rfl
    map_one_left := r.path_one
    prop' := fun t x hx => (r.path_fixed t x hx).trans (r.path_fixed 0 x hx).symm }

end Radial
end ANNS.ChapterIII.Triangulations
