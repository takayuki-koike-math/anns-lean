module

public import Oka.AnalyticSpaceOpenBase
public import Oka.AnalyticSpaceOpenGlue

/-! Descent of analytic morphisms along any covering family of open immersions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace OpenFamily
open OpenPart
variable {I : Type} {C : I → AnalyticSpace} {u : ∀ i, C i ⟶ X}
variable (a : ∀ i, OpenImmersion (u i)) (c : ∀ x : X, ∃ i, x ∈ Set.range (u i).base)

include a c

theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, u i ≫ f = u i ≫ g) : f = g := by
  apply local_ext
  intro x
  obtain ⟨i,hx⟩ := c x
  obtain ⟨v,b,_⟩ := (a i).factor (inclusion (a i).image) (fun t => t.property)
  exact ⟨_,hx,by rw [← b,Category.assoc,Category.assoc,h]⟩

theorem glue (w : ∀ i, C i ⟶ Y)
    (h : ∀ i j {T : AnalyticSpace} (f : T ⟶ C i) (g : T ⟶ C j),
      f ≫ u i = g ≫ u j → f ≫ w i = g ≫ w j) :
    ∃! k : X ⟶ Y, ∀ i, u i ≫ k = w i := by
  let U := fun i => (a i).image
  choose v b using fun i => ((a i).factor (inclusion (U i)) (fun x => x.property)).exists
  have e (i j) : restrict (inf_le_left : U i ⊓ U j ≤ U i) ≫ v i ≫ w i =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) ≫ v j ≫ w j := by
    rw [← Category.assoc,← Category.assoc]
    apply h
    rw [Category.assoc,Category.assoc,b,b,restrict_comp,restrict_comp]
  obtain ⟨k,p,_⟩ := OpenPart.glue U (fun i => v i ≫ w i) c e
  have r (i) : u i ≫ k = w i := by
    have := (a i).mono
    have d : (a i).ontoImage ≫ v i = 𝟙 _ := by
      apply (cancel_mono (u i)).mp
      rw [Category.assoc,b,(a i).image_comp,Category.id_comp]
    conv_lhs => lhs; rw [← (a i).image_comp]
    rw [Category.assoc,p,← Category.assoc,d,Category.id_comp]
  exact ⟨k,r,fun _ t => hom_ext a c fun i => (t i).trans (r i).symm⟩
end OpenFamily
end Oka.Grauert.AnalyticSpace
