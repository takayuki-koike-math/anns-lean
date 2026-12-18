module

public import Oka.AnalyticSpacePatchProjections

/-! Two maps into the glued product agreeing on the two projections coincide, including at nonreduced points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

theorem jointly_monic {f g : W ⟶ space X Z} (l : f ≫ left X Z = g ≫ left X Z)
    (r : f ≫ right X Z = g ≫ right X Z) : f = g := by
  have e (w : W) : f.base w = g.base w :=
    (base_pair (f.base w)).symm.trans
      ((Prod.ext (base_apply l w) (base_apply r w)).trans (base_pair (g.base w)))
  apply OpenPart.local_ext
  intro w
  obtain ⟨i,h⟩ := covers (f.base w)
  let U := pre f.base (immersion i).image
  let m := OpenPart.inclusion U
  obtain ⟨a,p,_⟩ := (immersion i).factor (m ≫ f) (fun t => t.property)
  have k (t : U) : (m ≫ g).base t ∈ Set.range (inclusion i).base := by
    change g.base t.val ∈ Set.range (inclusion i).base
    rw [← e]
    exact t.property
  obtain ⟨b,q,_⟩ := (immersion i).factor (m ≫ g) k
  have d : a = b := by
    apply (chart i).hom_ext
    · rw [← left_chart,← Category.assoc,← Category.assoc,p,q,Category.assoc,l,Category.assoc]
    rw [← right_chart,← Category.assoc,← Category.assoc,p,q,Category.assoc,r,Category.assoc]
  exact ⟨U,h,p.symm.trans ((congrArg (· ≫ inclusion i) d).trans q)⟩
end ProductPatch
end Oka.Grauert.AnalyticSpace
