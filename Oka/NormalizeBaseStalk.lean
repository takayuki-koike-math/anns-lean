module

public import Oka.NormalizeStalkTests
public import Oka.ReducedStalk

/-! The stalk of the structure sheaf in any analytic model, with all germ values specified. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

variable (m : Model A Z u v p)
include m

/-- Direct coordinate description of the actual structure stalk. -/
theorem Model.base_comparison :
    ∃ c : stalk A.R p ≃+* Third.LocalRing Z (u p), ∀ (U : Opens X) (hp : p ∈ U)
      (s : Coeff A.R U), Third.realize Z (u p) (c (germ A.R hp s)) =
        ((sectionFn A U s ∘ v) : Germ (𝓝[Z] (u p)) ℂ) := by
  have j : Tendsto v (𝓝[Z] (u p)) (𝓝[univ] p) := by
    rw [nhdsWithin_univ]
    exact m.atPoint.back
  apply (baseTest A).equiv j (m.forward.mono_left nhdsWithin_le_nhds)
    (m.inverse.filter_mono nhdsWithin_le_nhds) (Third.realize Z (u p)) (Third.realize_injective _ _)
  · intro U h s
    obtain ⟨g,hg,e⟩ := m.regular_iff.mp (sectionFn_hol (A := A) s h)
    exact ⟨_,(Third.realize_apply Z hg).trans
      (Germ.coe_eq.mpr (eventually_nhdsWithin_iff.mpr e))⟩
  intro x
  obtain ⟨g,hg,rfl⟩ := Third.residue_surj x
  obtain ⟨U,h,s,e⟩ := m.atPoint.pull hg
  refine ⟨U,h,s,(Third.realize_apply Z hg).trans (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [near_test j h,m.atPoint.right] with z hz he
  change g z = sectionFn A U s (v z)
  rw [sectionFn_apply _ hz,e,Function.comp_apply,he]

def Model.baseEquiv : stalk A.R p ≃+* Third.LocalRing Z (u p) := m.base_comparison.choose

theorem Model.base_germ (h : p ∈ U) (s : Coeff A.R U) :
    Third.realize Z (u p) (m.baseEquiv (germ A.R h s)) =
      ((sectionFn A U s ∘ v) : Germ (𝓝[Z] (u p)) ℂ) :=
  m.base_comparison.choose_spec U h s
end Oka.Grauert.Normalize
