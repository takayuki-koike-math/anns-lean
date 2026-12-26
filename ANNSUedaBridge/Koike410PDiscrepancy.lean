module

public import ANNSUedaBridge.Koike410PGenerator

/-! # ANNS V.4.10. Exact discrepancy of the reciprocal defining functions on overlaps -/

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

variable {D}
omit [Nonempty Y] in
theorem base_mem {z : Total D} (h : z ∈ (chart D i).source) : base D z ∈ D.U i :=
  ((source_iff _).mp h).1

/-- Transition of the conormal equations, in the convention tᵢⱼ vⱼ − vᵢ. -/
def multiplier (D : Presentation B J L) (i j : J) (z : Total D) : ℂ :=
  slope D j i (base D z)

def translate (D : Presentation B J L) (i j : J) (z : Total D) : ℂ :=
  D.a i j (base D z)

omit [Nonempty Y] in
theorem multiplier_inv {z : Total D} (hi : z ∈ (chart D i).source)
    (hj : z ∈ (chart D j).source) :
    multiplier D i j z * slope D i j (base D z) = 1 :=
  invert (L := L) (D.d j) (D.d i) (D.within j (base_mem hj)) (D.within i (base_mem hi))

omit [Nonempty Y] in
theorem cross {z : Total D} (hi : z ∈ (chart D i).source)
    (hj : z ∈ (chart D j).source) :
    equation D j z = (slope D i j (base D z) + translate D i j z * equation D j z) *
      equation D i z := by
  have hm : param D j (chart D j z) ∈ (chart D i).source := by rwa [param_chart hj]
  have u := (target_iff _).mp ((chart D j).map_source hj)
  have he := congrArg Prod.snd (transition_chart u hm)
  have hn := ((overlap u).mp hm).2
  rw [param_chart hj] at he
  change equation D i z = equation D j z / den D i j (chart D j z) at he
  have g := (div_eq_iff hn).mp he.symm
  rw [mul_comm,den,chart_base hj] at g
  exact g

omit [Nonempty Y] in
theorem discrepancy {z : Total D} (hi : z ∈ (chart D i).source)
    (hj : z ∈ (chart D j).source) :
    multiplier D i j z * equation D j z - equation D i z =
      multiplier D i j z * translate D i j z * (equation D i z * equation D j z) := by
  linear_combination multiplier D i j z * cross hi hj + equation D i z * multiplier_inv hi hj

theorem translate_hol (i j : J) :
    letI := surface b D
    ContMDiffOn I₂ 𝓘(ℂ) ∞ (translate D i j) ((chart D i).source ∩ (chart D j).source) := by
  let := surface b D
  intro z hz
  exact ((scalar_iff b D).mp ((D.translation (base_mem hz.1) (base_mem hz.2)).comp
    (regular_base D z))).contMDiffWithinAt

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
