module

public import Oka.AnalyticSpacePatchUnique

/-! Pairs of arbitrary analytic morphisms glue uniquely to a morphism into the product. -/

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

variable (f : W ⟶ X) (g : W ⟶ Z)

abbrev neighborhood (i : X × Z) : Opens W :=
  pre (pairArrow f.base g.base) (chart i).domain

theorem pair_near (i : X × Z) :
    ∃ h : OpenPart.space (neighborhood f g i) ⟶ space X Z,
      h ≫ left X Z = OpenPart.inclusion (neighborhood f g i) ≫ f ∧
      h ≫ right X Z = OpenPart.inclusion (neighborhood f g i) ≫ g := by
  let m := OpenPart.inclusion (neighborhood f g i)
  obtain ⟨a,k,l⟩ := (chart i).exists_lift (m ≫ f) (m ≫ g) (fun t => t.property)
  exact ⟨a ≫ inclusion i,by rw [Category.assoc,left_chart,k],
    by rw [Category.assoc,right_chart,l]⟩

theorem pairing : ∃! h : W ⟶ space X Z, h ≫ left X Z = f ∧ h ≫ right X Z = g := by
  choose v p q using pair_near f g
  let U := neighborhood f g
  have c (w : W) : ∃ i, w ∈ U i := ⟨_,chart_mem (X := X) (Z := Z) (f.base w,g.base w)⟩
  let P {T : AnalyticSpace} (a : T ⟶ W) (b : T ⟶ space X Z) :=
    b ≫ left X Z = a ≫ f ∧ b ≫ right X Z = a ≫ g
  have m {T S : AnalyticSpace} (l : S ⟶ T) {a : T ⟶ W} {b : T ⟶ space X Z}
      (h : P a b) : P (l ≫ a) (l ≫ b) := by
    unfold P
    simp only [Category.assoc,h.1,h.2,and_self]
  obtain ⟨h,b,_⟩ := OpenPart.glue_of_local U v c (P := @P)
    (fun i => ⟨p i,q i⟩) @m
    (fun d e => jointly_monic (d.1.trans e.1.symm) (d.2.trans e.2.symm))
  have l : h ≫ left X Z = f := by
    apply OpenPart.local_ext
    intro w
    obtain ⟨i,t⟩ := c w
    exact ⟨U i,t,by rw [← Category.assoc,b,p]⟩
  have r : h ≫ right X Z = g := by
    apply OpenPart.local_ext
    intro w
    obtain ⟨i,t⟩ := c w
    exact ⟨U i,t,by rw [← Category.assoc,b,q]⟩
  exact ⟨h,⟨l,r⟩,fun _ e => jointly_monic (e.1.trans l.symm) (e.2.trans r.symm)⟩
end ProductPatch
end Oka.Grauert.AnalyticSpace
