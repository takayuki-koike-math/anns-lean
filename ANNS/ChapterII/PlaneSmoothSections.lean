module

public import ANNS.ChapterII.PlanePrimitive

/-! # ANNS Exercise II.1. Smooth sections on arbitrary open subsets of a plane domain -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

abbrev smooth (Ω : Opens ℂ) := smoothFunctions 𝓘(ℝ,ℂ) (TopCat.of Ω)
abbrev scalars (Ω : Opens ℂ) := integers (TopCat.of Ω)

variable {Ω : Opens ℂ} {U V : Opens (TopCat.of Ω)}

def coord (x : U) : ℂ := x.val.val
def extFun (f : U → ℂ) := Function.extend coord f (fun _ ↦ 0)

theorem coord_open (U : Opens (TopCat.of Ω)) : IsOpenMap (coord (U := U)) :=
  Ω.isOpen.isOpenMap_subtypeVal.comp U.isOpen.isOpenMap_subtypeVal

theorem coord_range (U : Opens (TopCat.of Ω)) : IsOpen (Set.range (coord (U := U))) :=
  (coord_open U).isOpen_range

@[simp] theorem ext_coord (f : U → ℂ) (x : U) : extFun f (coord x) = f x :=
  Function.Injective.extend_apply (show Function.Injective (coord (U := U)) from
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)) f _ x

theorem pull_eq (f : U → ℂ) (g : ℂ → ℂ) (x : U) (h : ∀ y, f y = g (coord y)) :
    extFun f =ᶠ[𝓝 (coord x)] g := by
  filter_upwards [(coord_range U).mem_nhds (Set.mem_range_self x)] with z hz
  obtain ⟨y,rfl⟩ := hz
  exact (ext_coord f y).trans (h y)

theorem smooth_iff (f : U → ℂ) :
    f ∈ (smooth Ω).ring U ↔ ContDiffOn ℝ ∞ (extFun f) (Set.range (coord (U := U))) := by
  constructor
  · intro hf z hz
    obtain ⟨x,rfl⟩ := hz
    obtain ⟨W,hw,i,g,hg⟩ := (show (smooth Ω).represents.sheafify.pred f from hf) x
    have h : (fun y : Ω ↦ extFun f y.val) =ᶠ[𝓝 x.val] g := by
      filter_upwards [W.isOpen.mem_nhds hw] with y hy
      exact (ext_coord f ⟨y,i.le hy⟩).trans (hg ⟨y,hy⟩).2.symm
    have ha : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ g x.val := (hg ⟨x.val,hw⟩).1
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp
      (ha.congr_of_eventuallyEq h))).contDiffWithinAt
  · intro hf
    apply TopCat.PrelocalPredicate.sheafifyOf (P := (smooth Ω).represents)
    refine ⟨fun y ↦ extFun f y.val,fun x ↦ ⟨?_,ext_coord f x⟩⟩
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
      (hf.contDiffAt ((coord_range U).mem_nhds (Set.mem_range_self x))))

theorem of_plane {g : ℂ → ℂ} (h : ContDiffOn ℝ ∞ g (Set.range (coord (U := U)))) :
    (fun y : U ↦ g (coord y)) ∈ (smooth Ω).ring U := by
  apply (smooth_iff _).mpr
  exact h.congr fun _ ⟨y,hy⟩ ↦ hy ▸ ext_coord _ y

theorem at_point (f : (smooth Ω).ring U) (x : U) :
    ContDiffAt ℝ ∞ (extFun f.val) (coord x) :=
  ((smooth_iff f.val).mp f.property).contDiffAt ((coord_range U).mem_nhds (Set.mem_range_self x))

theorem scalar_const (a : (scalars Ω).ring U) (x : U) :
    extFun a.val =ᶠ[𝓝 (coord x)] fun _ ↦ a.val x := by
  obtain ⟨W,hw,i,g,hg⟩ := (show (scalars Ω).represents.sheafify.pred a.val from a.property) x
  have h : ∀ᶠ y in 𝓝 x.val, g y = g x.val := (hg ⟨x.val,hw⟩).1.2
  have hc : Continuous (coord (U := U)) := continuous_subtypeVal.comp continuous_subtypeVal
  unfold EventuallyEq
  rw [← (coord_open U).map_nhds_eq hc.continuousAt,eventually_map]
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (h.and (W.isOpen.eventually_mem hw))] with y hy
  exact (ext_coord a.val y).trans (((hg ⟨y.val,hy.2⟩).2.symm.trans hy.1).trans
    (hg ⟨x.val,hw⟩).2)

end PlaneDolbeault

end ANNS.ChapterII
