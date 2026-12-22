module

public import ANNS.ChapterIII.UniformOmit
public import ANNS.ChapterIII.ManifoldIdentity

/-! # ANNS III.2.176. Local variation and the open mapping property at every finite point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

namespace Pole

variable {p : X} (P : Pole A p F)

include P in
theorem near_ne (w : ℂ) : ∀ᶠ y in 𝓝 p,y ≠ p → F y ≠ w := by
  have hc : ContinuousAt (fun x => w * P.t x) p :=
    continuousAt_const.mul (P.t.continuousAt P.mem)
  have h : w * P.t p ≠ 1 := by simp [P.center]
  filter_upwards [P.t.open_source.mem_nhds P.mem,hc.eventually_ne h] with y hy hn he hw
  exact hn (by rw [← hw,P.reciprocal y hy he,inv_mul_cancel₀ (P.nonzero hy he)])

variable [T1Space X] [PreconnectedSpace X]

include P in
theorem varies_at (hx : x ≠ p) (w : ℂ) : ¬ F =ᶠ[𝓝 x] fun _ => w := by
  intro he
  let S := interior {y | F y = w} ∩ {p}ᶜ
  have hc : p ∉ closure S := by
    intro h
    obtain ⟨y,⟨hm,hn⟩,hy⟩ :=
      ((mem_closure_iff_frequently.mp h).and_eventually (P.near_ne w)).exists
    exact hy hn (interior_subset hm)
  have hcl : IsClopen S := by
    refine ⟨isClosed_of_closure_subset fun y hy => ?_,isOpen_interior.inter
      isClosed_singleton.isOpen_compl⟩
    have hn : y ≠ p := fun h => hc (h ▸ hy)
    exact ⟨mem_interior_iff_mem_nhds.mpr (Cartan.Boundary.Concavity.identity_near
      (P.good y hn) (g:=fun _ => w) analyticAt_const (closure_mono inter_subset_left hy)),hn⟩
  have hall := hcl.eq_univ ⟨x,mem_interior_iff_mem_nhds.mpr he,hx⟩
  exact hc (subset_closure (hall.symm ▸ mem_univ p))

include P in
theorem nhds (b₁ : A.Pure 1) (hx : x ≠ p) : 𝓝 (F x) ≤ Filter.map F (𝓝 x) := by
  let d := chart b₁ x
  have hm := TranslationCurve.center b₁ x
  have hh := (good_chart_iff hm).mp (P.good x hx)
  have hv := hh.eventually_constant_or_nhds_le_map_nhds
  rw [Function.comp_apply,d.left_inv hm,← Filter.map_map] at hv
  refine (hv.resolve_left fun h => P.varies_at hx (F x) ?_).trans
    (Filter.map_mono (d.tendsto_symm hm))
  filter_upwards [(d.continuousAt hm).eventually h,d.eventually_left_inverse hm] with y e hy
  exact (congrArg F hy).symm.trans e

end Pole

end ANNS.ChapterIII.Uniformization
