module

public import ANNS.ChapterIII.QuotientModelChart

/-! # Restricting a chart to an open containing its range. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


open Oka.Stein.Open

theorem into_open {j : Z → X} (c : Chart C A j) (k : ∀ z, j z ∈ U) :
    Chart C (onOpen A U) (fun z => (⟨j z,k z⟩ : U)) where
  emb := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.of_comp
    exact c.emb
  pull := by
    intro P Q h b
    have i : MapsTo j P (up U Q) := fun z hz => ⟨⟨j z,k z⟩,h hz,rfl⟩
    obtain ⟨t,ht⟩ := c.pull i b
    exact ⟨t,fun x _ => ht x (i x.property)⟩
  forward := by
    intro P a
    obtain ⟨T,b,he,hb⟩ := c.forward P a
    let f := fun z => (⟨j z,k z⟩ : U)
    have ho : IsOpenEmbedding f := by
      apply U.isOpen.isOpenEmbedding_subtypeVal.of_comp
      exact c.emb
    let Q : Opens U := ⟨f '' P,ho.isOpenMap _ P.isOpen⟩
    have i : up U Q ≤ T := by
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [← SetLike.mem_coe,he]
      exact ⟨z,hz,rfl⟩
    refine ⟨Q,ρ A.R i b,rfl,fun x hx => ?_⟩
    let z : up U Q := ⟨j x,(up_mem U (f x)).mpr hx⟩
    exact (hb x (i z.property)).trans (A.res i z b).symm

end ANNS.ChapterIII.SteinCover.QuotientModel
