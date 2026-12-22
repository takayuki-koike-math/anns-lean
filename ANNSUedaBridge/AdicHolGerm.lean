module

public import ANNSUedaBridge.AdicHolPlane

/-! # ANNS IV.2.20–24. Map to the one-variable analytic local ring of I.9.2 -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

def toGerm (h : c ∈ U) : Hol U →+* O c where
  toFun a := germ (represented a c h)
  map_zero' := by
    rw [← germ_zero]
    apply (germ_eq _ _).mpr
    filter_upwards [U.isOpen.mem_nhds h] with z hz
    exact ext_eq _ hz
  map_one' := by
    rw [← germ_one]
    apply (germ_eq _ _).mpr
    filter_upwards [U.isOpen.mem_nhds h] with z hz
    exact ext_eq _ hz
  map_mul' a b := by
    rw [← germ_mul]
    apply (germ_eq _ _).mpr
    filter_upwards [U.isOpen.mem_nhds h] with z hz
    rw [ext_eq _ hz,Pi.mul_apply,ext_eq _ hz,ext_eq _ hz]
    rfl
  map_add' a b := by
    rw [← germ_add]
    apply (germ_eq _ _).mpr
    filter_upwards [U.isOpen.mem_nhds h] with z hz
    rw [ext_eq _ hz,Pi.add_apply,ext_eq _ hz,ext_eq _ hz]
    rfl

theorem germ_restrict (i : V ≤ U) (h : c ∈ V) (a : Hol U) :
    toGerm h (restrict i a) = toGerm (i h) a := by
  apply (germ_eq (represented (restrict i a) c h) (represented a c (i h))).mpr
  filter_upwards [V.isOpen.mem_nhds h] with z hz
  rw [ext_eq _ hz,ext_eq _ (i hz)]
  rfl

theorem germ_section (h : c ∈ U) {f : ℂ → ℂ} (q : AnalyticOnNhd ℂ f U) :
    toGerm h (sectionOf q) = germ (q c h) := by
  apply (germ_eq (represented (sectionOf q) c h) (q c h)).mpr
  filter_upwards [U.isOpen.mem_nhds h] with z hz
  exact ext_eq _ hz

theorem determined (h : c ∈ U) (hU : IsPreconnected (U : Set ℂ)) : Injective (toGerm h) := by
  intro a b e
  have t := (germ_eq (represented a c h) (represented b c h)).mp e
  have r := (represented a).eqOn_of_preconnected_of_eventuallyEq (represented b) hU h t
  apply Subtype.ext
  funext z
  exact (ext_eq a.val z.property).symm.trans ((r z.property).trans (ext_eq b.val z.property))

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
