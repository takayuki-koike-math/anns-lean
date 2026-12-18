module

public import Oka.AnalyticSpaceSplitRestrict

/-! Analytic pullback of a split extension is the split extension by the mathlib pullback of its module, over any analytic map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension Stein.Thickening


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {M M' : SheafOfModules.{0} X.R} {N N' : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (m' : Coherent X.R M') (n : Coherent Y.R N) (n' : Coherent Y.R N')
variable (f : X ⟶ Y) (g : W ⟶ X) {U : Opens Y}

theorem jointly (r s : W ⟶ space (back_coherent n f))
    (e : r ≫ along n f = s ≫ along n f)
    (k : r ≫ proj (back_coherent n f) = s ≫ proj (back_coherent n f)) : r = s := by
  let g := s ≫ proj (back_coherent n f)
  obtain ⟨b,z,rb⟩ := exists_lift (back_coherent n f) g r k
  obtain ⟨c,h,sc⟩ := exists_lift (back_coherent n f) g s rfl
  rw [← rb,← sc,lift_along,lift_along] at e
  have t : b = c := Ringed.unique f.lift.σ (lift_injective n (g ≫ f)
    (contract f g b) (contract_vanishes f g b z) e)
  subst c
  exact rb.symm.trans sc

theorem universal (r : W ⟶ space n) (w : r ≫ proj n = g ≫ f) :
    ∃ a : W ⟶ space (back_coherent n f), a ≫ along n f = r ∧
      a ≫ proj (back_coherent n f) = g := by
  obtain ⟨b,z,rb⟩ := exists_lift n (g ≫ f) r w
  exact ⟨_,(lift_extended n f g b z).trans rb,lift_proj _ _ _ _⟩

theorem cartesian :
    IsPullback (along n f) (proj (back_coherent n f)) (proj n) f := by
  choose l h k using fun s : PullbackCone (proj n) f =>
    universal n f s.snd s.fst s.condition
  exact ⟨⟨along_proj n f⟩,⟨PullbackCone.IsLimit.mk (along_proj n f) l h k
    (fun s t a b => jointly n f t (l s) (a.trans (h s).symm) (b.trans (k s).symm))⟩⟩
end Split
end Oka.Grauert.AnalyticSpace
