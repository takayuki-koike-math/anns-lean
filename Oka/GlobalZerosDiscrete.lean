module

public import Oka.GlobalZerosPrincipal

/-! Over a reduced discrete Stein space, membership in a finitely generated ideal is given by its zero set, with exponent one. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (b : Atlas B) (H : IsStein B) {J : Type} [Fintype J]
include b H

theorem discrete (d : DiscreteTopology Y) (f : J → B.Global) :
    ideal f = vanishingIdeal (unthick B) f := by
  let D := unthick B
  let _ := Adic.ring D
  refine le_antisymm (Ideal.le_radical.trans (radical_le D f)) ?_
  intro g hg
  apply (global_iff D f g H H.structure_coherent).mpr
  intro p
  by_cases h : p ∈ zeroSet D f
  · let V : Opens Y := ⟨{p},isOpen_discrete _⟩
    have hz : ρ B.R (le_top : V ≤ ⊤) g = 0 := by
      apply B.ext
      intro y
      rw [B.res,map_zero]
      have k : y.val = p := y.property
      change B.val g y.val = 0
      rw [k]
      exact hg _ h
    have e := congrArg (germ B.R (show p ∈ V from rfl)) hz
    rw [StalkRing.restrict,map_zero] at e
    exact (show global B.R p g = 0 from e).symm ▸ Ideal.zero_mem _
  rw [away D b f p h]
  trivial

theorem divide (d : DiscreteTopology Y) (f g : B.Global)
    (h : ∀ y, B.val f y = 0 → B.val g y = 0) : f ∣ g := by
  let _ := Adic.ring (unthick B)
  have e : g ∈ ideal (single f) := (discrete b H d _).ge
    (show g ∈ vanishingIdeal (unthick B) (single f) from fun y hy => h y (hy ()))
  obtain ⟨a,ha⟩ := (member_iff f g).mp e
  exact ⟨a,ha.trans (mul_comm _ _)⟩
end Oka.Grauert.GlobalZeros
