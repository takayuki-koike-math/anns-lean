module

public import ANNS.ChapterIII.UedaCenterValue

/-! # ANNS V.4.6. Tangential derivative and a uniform choice on the whole curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

namespace PolarJets

variable (R : PolarJets B P m)

theorem center_derivative (hi : z ∈ P.U i) :
    D (co (R.regularPart i)) (adapted P i z.val) Plane.T =
      -deriv (barPart P i (R.cover.anti i)) (tangentChart P i z) := by
  have e : axis (tangentChart P i z) = adapted P i z.val := (adapted_eq hi).symm
  have hd : DifferentiableAt ℝ (co (R.regularPart i)) (axis (tangentChart P i z)) := by
    rw [e]
    exact (smooth_co (R.pull_regular hi).self_of_nhds).differentiableAt (by simp)
  have h := R.axis_derivative hi
  rw [D_chain hd axis.differentiableAt,axis.hasFDerivAt.fderiv,e] at h
  exact h

theorem alternative (z : S) :
    let i := R.cover.index z
    D (co (R.regularPart i)) (adapted P i z.val) Plane.T ≠ 0 ∨
      0 < (levi (rc (R.auxiliary i)) (adapted P i z.val) Plane.T Plane.T).re := by
  dsimp only
  by_cases he : z ∈ R.cover.exceptions
  · right
    rw [Plane.cut_tangent (R.cut_axis he)]
    exact zero_lt_one
  · left
    rw [R.center_derivative (R.cover.mem z)]
    exact neg_ne_zero.mpr (R.cover.nonzero z he)

def works (z : S) (δ : ℝ) : Prop :=
  ∃ i : J, z ∈ P.U i ∧ 0 < Plane.density (R.regularPart i) (R.auxiliary i)
    (adapted P i z.val) δ

theorem local_choice (z : S) :
    ∀ᶠ q in 𝓝 z ×ˢ 𝓝[>] (0:ℝ), R.works q.1 q.2 := by
  let i := R.cover.index z
  have hi : z ∈ P.U i := R.cover.mem z
  have h := Plane.density_near ((R.pull_regular hi).self_of_nhds.of_le (by simp))
    ((R.pull_cut hi).self_of_nhds.of_le (by simp)) (R.alternative z)
  let l := 𝓝 z ×ˢ 𝓝[>] (0:ℝ)
  have hx : Tendsto Prod.fst l (𝓝 z) := tendsto_fst
  have hy : Tendsto Prod.snd l (𝓝[>] (0:ℝ)) := tendsto_snd
  have hv : Tendsto (fun q : S × ℝ => adapted P i q.1.val) l (𝓝 (adapted P i z.val)) :=
    ((adapted P i).continuousAt (admitted hi)).tendsto.comp
      (continuous_subtypeVal.continuousAt.tendsto.comp hx)
  filter_upwards [hx.eventually ((P.U i).isOpen.eventually_mem hi),(hv.prodMk hy).eventually h]
    with q hq hd
  exact ⟨i,hq,hd⟩

theorem uniform [CompactSpace S] : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z : S, R.works z δ :=
  Plane.compact_parameter R.local_choice

theorem choose_parameter [CompactSpace S] : ∃ δ : ℝ, 0 < δ ∧ ∀ z : S, R.works z δ :=
  ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and R.uniform).exists

end PolarJets

end ANNS.ChapterIII.UedaLevi
