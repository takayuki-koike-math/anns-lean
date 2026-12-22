module

public import ANNS.ChapterIII.UniformAtlas

/-! # ANNS III.2.176. A meromorphic coordinate with one simple pole. -/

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

/-- An honest pole chart, with the value of the function at the pole left arbitrary. -/
structure Pole (A : Atlas X) (p : X) (F : X → ℂ) where
  good : ∀ x, x ≠ p → A.Good F x
  t : OpenPartialHomeomorph X ℂ
  mem : p ∈ t.source
  center : t p = 0
  regular : ∀ x ∈ t.source,A.Good t x
  reciprocal : ∀ x ∈ t.source,x ≠ p → F x = (t x)⁻¹

namespace Pole

variable {p : X} (P : Pole A p F)

theorem nonzero (hx : x ∈ P.t.source) (hp : x ≠ p) : P.t x ≠ 0 :=
  fun h => hp (P.t.injOn hx P.mem (h.trans P.center.symm))

theorem zero_mem : 0 ∈ P.t.target := P.center ▸ P.t.map_source P.mem

def shifted (p : X) (F : X → ℂ) (w : ℂ) (x : X) : ℂ :=
  if x = p then 0 else (F x - w)⁻¹

omit [TopologicalSpace X] in
theorem shifted_inj (hw : w ∉ F '' {p}ᶜ) (hi : InjOn F {p}ᶜ) :
    Injective (shifted p F w) := by
  have hs (x : X) (h : x ≠ p) : shifted p F w x ≠ 0 := by
    rw [shifted,ite_eq_right h]
    exact inv_ne_zero (sub_ne_zero.mpr (fun e => hw ⟨x,h,e⟩))
  intro x y e
  by_cases hx : x = p
  · subst x
    by_contra he
    exact hs y (Ne.symm he) (e.symm.trans (ite_eq_left rfl))
  by_cases hy : y = p
  · subst y
    exact (hs x hx (e.trans (ite_eq_left rfl))).elim
  rw [shifted,shifted,ite_eq_right hx,ite_eq_right hy] at e
  exact hi hx hy (sub_left_injective (inv_injective e))

include P in
theorem shifted_regular [T1Space X] (hw : w ∉ F '' {p}ᶜ) : A.Regular line (shifted p F w) := by
  intro x
  apply line_iff.mpr
  by_cases hx : x = p
  · subst x
    have hg : AnalyticAt ℂ (fun z : ℂ => z / (1 - w * z)) (P.t p) := by
      apply analyticAt_id.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      simp [P.center]
    apply ((line_good.mpr hg).comp (line_iff.mpr (P.regular p P.mem))).congr
    filter_upwards [P.t.open_source.mem_nhds P.mem] with y hy
    change P.t y / (1 - w * P.t y) = _
    rw [shifted]
    split
    · next h => simp [h,P.center]
    · next h =>
      rw [P.reciprocal _ hy h,← one_div (P.t y),div_sub' (P.nonzero hy h),inv_div,mul_comm w]
  · have hg : AnalyticAt ℂ (fun z : ℂ => (z - w)⁻¹) (F x) :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr (fun h => hw ⟨x,hx,h⟩))
    apply ((line_good.mpr hg).comp (line_iff.mpr (P.good x hx))).congr
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (ite_eq_right hy).symm

end Pole

end ANNS.ChapterIII.Uniformization
