module

public import Oka.UniformEntire
public import Oka.CutRelationLimits

/-! A single neighbourhood works for all section relations written with coefficients defined on the same Stein chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {M N : SheafOfModules.{0} A.R}
open scoped Entire Charts
variable (D : Place A W) (i : W ≤ U) (s : I → Sec M U)

def holds (p : W) (b : Row A.R I W) : Prop :=
  ∃ (L : Opens X) (l : L ≤ W), p.val ∈ L ∧ lin s (l.trans i) (cut l b) = 0

abbrev relations (p : W) := test (D.j p) (D.kernel p i s)

theorem holds_iff (p : W) {a : I → Entire.E D.V} {b : Row A.R I W}
    (h : D.Represents a b) :
    holds i s p b ↔ a ∈ relations D i s p := by
  refine ⟨?_,D.detect p i s h⟩
  rintro ⟨L,l,hp,e⟩
  refine ⟨fun r => Entire.val (a r),fun _ => Entire.analytic _ _,fun _ => rfl,
    L,l,hp,cut l b,e,fun r z => ?_⟩
  exact (A.res l z _).trans (h r (Opens.inclusion l z)).symm

theorem stable_relations [SecondCountableTopology X] (p : W) :
    ∀ᶠ y in 𝓝 p, relations D i s p ≤ relations D i s y := by
  refine uniform (l := 𝓝 p) (relations D i s p) (closed _ _) (relations D i s)
    (fun _ => closed _ _) ?_
  intro a ha
  have h : D.Represents a (fun r => D.trace.map (a r)) :=
    fun r z => (D.trace.ev z (a r)).symm
  obtain ⟨L,l,hp,e⟩ := (holds_iff D i s p h).mpr ha
  filter_upwards [(continuous_subtypeVal.tendsto p).eventually (L.isOpen.mem_nhds hp)]
    with y hy
  exact (holds_iff D i s y h).mp ⟨L,l,hy,e⟩

include D in
theorem chart [SecondCountableTopology X] (p : W) :
    ∀ᶠ y in 𝓝 p, ∀ b : Row A.R I W, holds i s p b → holds i s y b := by
  filter_upwards [stable_relations D i s p] with y hy b hb
  choose a ha using fun r => D.ext (b r)
  have h : D.Represents a b := ha
  exact (holds_iff D i s y h).mpr (hy ((holds_iff D i s p h).mp hb))
end Oka.Grauert.Uniformity
