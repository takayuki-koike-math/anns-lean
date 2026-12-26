module

public import ANNSUedaBridge.Koike410PTrivialization
public import ANNSUedaBridge.Koike410PReciprocal

/-! # ANNS V.4.10. The chart v = 1/w at infinity in every original affine frame -/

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

def atZero : OpenPartialHomeomorph ℂ Fibre :=
  (Topology.IsOpenEmbedding.toOpenPartialHomeomorph OnePoint.some OnePoint.isOpenEmbedding_coe).trans
    reciprocal.toOpenPartialHomeomorph

theorem zero_domain (v : ℂ) : v ∈ atZero.source := ⟨trivial,trivial⟩
theorem zero_chart : atZero 0 = OnePoint.infty := reverse_zero
theorem chart_ne {v : ℂ} (h : v ≠ 0) : atZero v = OnePoint.some v⁻¹ := reverse_of_ne h

theorem zero_range : atZero.target = {OnePoint.some (0:ℂ)}ᶜ := by
  ext w
  constructor
  · intro h e
    have v := atZero.right_inv h
    change reverse (OnePoint.some (atZero.symm w)) = w at v
    have a := congrArg reverse v
    rw [involutive,show w = OnePoint.some 0 from e,reverse_zero] at a
    exact OnePoint.coe_ne_infty _ a
  · intro h
    have b : reverse w ≠ OnePoint.infty := by
      intro e
      exact h (involutive.injective (e.trans reverse_zero.symm))
    obtain ⟨v,e⟩ := OnePoint.ne_infty_iff_exists.mp b
    have a : atZero v = w := (congrArg reverse e).trans (involutive w)
    exact a ▸ atZero.map_source (zero_domain v)

variable (D : Presentation B J L) (i : J)

def param (p : X × ℂ) : Total D := write D i (p.1,atZero p.2)

theorem param_zero (x : X) : param D i (x,0) = infinity D x := by
  change write D i (x,atZero 0) = _
  rw [zero_chart,write_infinity]

theorem param_ne (x : X) {z : ℂ} (h : z ≠ 0) :
    param D i (x,z) = embed D (D.put i (x,z⁻¹)) := by
  change write D i (x,atZero z) = _
  rw [chart_ne h,write_finite]

def chart [T2Space X] [T2Space Y] : OpenPartialHomeomorph (Total D) (X × ℂ) :=
  (trivialization D i).trans ((OpenPartialHomeomorph.refl X).prod atZero).symm

theorem chart_symm [T2Space X] [T2Space Y] : (chart D i).symm = (param D i : X × ℂ → Total D) := rfl

end Projective

end
end ANNS.ChapterV.Affine
