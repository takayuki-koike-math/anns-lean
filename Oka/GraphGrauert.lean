module

public import Oka.CutCriterion

/-! A sufficient condition for the general direct image theorem involving only ordinary Čech terms. It does not postulate expansions or estimates on cocycles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan

namespace Poly

def GraphInput : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] {E : Functions T} {I : Type} [Fintype I] (r : I → ℝ)
    {u : TopCat.of T ⟶ TopCat.of (polydisc (0 : I → ℂ) r)}
    (v : Map E (manifold (I → ℂ) (polydisc (0 : I → ℂ) r)) u),
    Atlas E → IsProperMap u → ∀ {L : SheafOfModules.{0} E.R}, Coherent E.R L →
    ∀ p, ∃ C : PairCover E u p,
      Cut.Input (smooth (polydisc (0 : I → ℂ) r)) C v L


theorem disc_of_graph (h : GraphInput) : DiscCase := by
  intro T _ _ _ _ E I _ r u v a hu L hL q
  let _ := (polydisc (0 : I → ℂ) r).isOpen.locallyCompactSpace
  exact Cut.of_graph v (atlas _) (Cut.localCuts _) hL (h r v a hu hL) q

end Poly

theorem general_of_graph (h : Poly.GraphInput) : GeneralCase :=
  general_iff_polydisc.mpr (Poly.disc_of_graph h)

end Oka.Grauert
