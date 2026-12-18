module

public import Oka.AnalyticSpaceImageFiniteTests

/-! Maps from one-point infinitesimal subspaces jointly detect germs, equality of morphisms and containment of arbitrary closed subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

theorem detect_zero (y : Y) (r : Y.LocalRing y)
    (a : ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), ClosedImmersion i →
      ∀ (t : D) (e : i.base t = y), i.atPoint t e r = 0) : r = 0 := by
  let m := StalkRing.maximal Y.T y
  have b : m ≠ ⊤ := by
    rw [show m = _ from StalkRing.maximal_eq Y.T Y.atlas y]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  change r ∈ (⊥ : Ideal (Y.LocalRing y))
  rw [← Nullstellensatz.intersection m b ⊥,Ideal.mem_iInf]
  intro n
  rw [bot_sup_eq]
  by_cases w : m ^ n = ⊤
  · rw [w]
    exact Submodule.mem_top
  obtain ⟨D,d,t,i,e,l,k⟩ := realize (m ^ n) w (n := n) le_rfl
  rw [← k,RingHom.mem_ker]
  exact a D d i l t e

theorem ext_by_jets {f g : Y ⟶ X}
    (a : ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y), ClosedImmersion i →
      i ≫ f = i ≫ g) : f = g := by
  apply Hom.ext (fun y => base_apply (a pt inferInstance (pointIn y) (pt_closed _)) star)
  intro y U p q s
  apply sub_eq_zero.mp
  apply detect_zero
  intro D d i l t e
  subst y
  rw [at_rfl,map_sub]
  exact sub_eq_zero.mpr ((comp_stalk i f t _).symm.trans
    ((Hom.agree (a D d i l) t U p q s).trans (comp_stalk i g t _)))

theorem killed (F : ClosedIdeal Y) (f : X ⟶ Y)
    (a : ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ X),
      ClosedImmersion i → F.Killed (i ≫ f)) : F.Killed f := by
  intro x r hr
  apply RingHom.mem_ker.mpr
  apply detect_zero
  intro D d i l t e
  subst x
  rw [at_rfl,← comp_stalk]
  exact a D d i l t hr

theorem le_iff {F G : ClosedIdeal Y} : F.ideal ≤ G.ideal ↔
    ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y),
      ClosedImmersion i → G.Killed i → F.Killed i := by
  refine ⟨fun e _ _ _ _ h x => (e _).trans (h x),fun a => ?_⟩
  apply ClosedIdeal.le_of_killed
  exact killed F G.inclusion fun D d i b =>
    a D d _ (b.comp G.immersion) (G.killed.comp G i)
end Infinitesimal
end Oka.Grauert.AnalyticSpace
