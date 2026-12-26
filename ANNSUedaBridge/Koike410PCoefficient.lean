module

public import ANNSUedaBridge.Koike410PDiscrepancy

/-! # ANNS V.4.10. Extracting the obstruction coefficient from the exact equation -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

omit [T2Space X] [T2Space Y] [Nonempty Y] in
theorem coefficient_calculation {v w d τ a r s c : ℂ} (hv : v ≠ 0)
    (e : w = d * v) (k : τ * w - v = τ * a * (v * w))
    (l : τ * (w + w ^ 2 * s) - (v + v ^ 2 * r) = w ^ 3 * c) :
    r = τ * a * d + τ * d ^ 2 * s - v * d ^ 3 * c := by
  subst w
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  linear_combination k - l

variable {D}
omit [Nonempty Y] in
theorem coefficient_identity (hi : x ∈ D.U i) (hj : x ∈ D.U j)
    {r s c : Total D → ℂ}
    (hr : ContinuousAt r (infinity D x)) (hs : ContinuousAt s (infinity D x))
    (hc : ContinuousAt c (infinity D x))
    (he : ∀ᶠ z in 𝓝 (infinity D x),
      slope D j i x * (equation D j z + equation D j z ^ 2 * s z) -
        (equation D i z + equation D i z ^ 2 * r z) = equation D j z ^ 3 * c z) :
    r (infinity D x) = slope D i j x * s (infinity D x) + D.a i j x := by
  let p := infinity D x
  let y : ℂ → Total D := fun v => embed D (D.put j (x,v⁻¹))
  let t := slope D j i x
  let u := slope D i j x
  let a := D.a i j x
  let d : Total D → ℂ := fun z => u + a * equation D j z
  let F := fun z => t * a * d z + t * d z ^ 2 * s z - equation D i z * d z ^ 3 * c z
  have mi : p ∈ (chart D i).source := (infinity_source _).mpr hi
  have mj : p ∈ (chart D j).source := (infinity_source _).mpr hj
  have ci : ContinuousAt (equation D i) p := ((chart D i).continuousAt mi).snd
  have cj : ContinuousAt (equation D j) p := ((chart D j).continuousAt mj).snd
  have cd : ContinuousAt d p := continuousAt_const.add (continuousAt_const.mul cj)
  have cf : ContinuousAt F p :=
    ((continuousAt_const.mul cd).add ((continuousAt_const.mul (cd.pow 2)).mul hs)).sub
      ((ci.mul (cd.pow 3)).mul hc)
  have hy : Tendsto y (𝓝[≠] (0:ℂ)) (𝓝 p) := section_limit hj
  have hl : r ∘ y =ᶠ[𝓝[≠] (0:ℂ)] F ∘ y := by
    filter_upwards [hy.eventually ((chart D i).open_source.eventually_mem mi),
      hy.eventually ((chart D j).open_source.eventually_mem mj),hy.eventually he] with v vi vj k
    have hv : equation D i (y v) ≠ 0 := by
      intro hz
      obtain ⟨z,hz⟩ := (chart_zero vi).mpr hz
      exact outside D z ⟨_,hz.symm⟩
    have hb : base D (y v) = x := D.proj j _ _ hj
    have e := cross vi vj
    have l := discrepancy vi vj
    rw [translate,hb] at e
    rw [multiplier,translate,hb] at l
    exact coefficient_calculation hv e l k
  have k : r p = F p := tendsto_nhds_unique_of_eventuallyEq (hr.tendsto.comp hy) (cf.tendsto.comp hy) hl
  have tv : t * u = 1 := multiplier_inv mi mj
  have ei : equation D i p = 0 := (chart_zero mi).mp (mem_range_self _)
  have ej : equation D j p = 0 := (chart_zero mj).mp (mem_range_self _)
  change r p = u * s p + a
  rw [k]
  unfold F d
  rw [ei,ej,mul_zero,add_zero]
  linear_combination (a + u * s p) * tv

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
