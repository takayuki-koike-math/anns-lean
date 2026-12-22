module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import ANNS.ChapterIII.CurveChangeIsolated

/-! # ANNS III.2.142. A deleted disk has no locally constant separation near its center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

include a in
theorem one_limit {g : X → ℂ} (hg : ∀ᶠ y in 𝓝[≠] x,A.Good g y) (hb : ∀ y, ‖g y‖ ≤ 1) :
    ∃ z, Tendsto g (𝓝[≠] x) (𝓝 z) := by
  let d := disk a x
  let G := g ∘ d.symm
  have hd : ∀ᶠ z in 𝓝[≠] (d x), DifferentiableAt ℂ G z := by
    filter_upwards [(disk_symm_punctured a x).eventually hg,
      mem_nhdsWithin_of_mem_nhds (d.open_target.mem_nhds (d.map_source (here a x)))] with z hz ht
    have h : AnalyticAt ℂ G (d (d.symm z)) :=
      (disk_good a x (d.map_target ht)).mp hz
    rw [d.right_inv ht] at h
    exact h.differentiableAt
  have hm := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd
    (show IsBoundedUnder (· ≤ ·) (𝓝[≠] (d x)) (fun z => ‖G z - G (d x)‖) from
      ⟨1+1, eventually_map.mpr (Eventually.of_forall fun z =>
        (norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))⟩)
  refine ⟨_,(hm.comp (disk_punctured (e:=d) (here a x))).congr' ?_⟩
  filter_upwards [(d.eventually_left_inverse (here a x)).filter_mono nhdsWithin_le_nhds]
    with y hy
  exact congrArg g hy

include a in
theorem no_cut {p : X → Prop} (hl : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y,p z ↔ p y)
    (hf : ∃ᶠ y in 𝓝[≠] x,p y) : ∀ᶠ y in 𝓝[≠] x,p y := by
  let g : X → ℂ := fun y => if p y then 1 else 0
  have hg : ∀ᶠ y in 𝓝[≠] x,A.Good g y := by
    filter_upwards [hl] with y hy
    apply (good_const (g y)).congr
    filter_upwards [hy] with z hz
    simp only [g,hz]
  obtain ⟨z,hz⟩ := one_limit a x hg (fun y => by simp only [g];split <;> simp)
  have he : z = (1:ℂ) := tendsto_nhds_unique_of_frequently_eq hz tendsto_const_nhds
    (hf.mono fun y hy => ite_eq_left hy)
  subst z
  filter_upwards [hz.eventually_ne one_ne_zero] with y hy
  exact by_contra fun he => hy (ite_eq_right he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange