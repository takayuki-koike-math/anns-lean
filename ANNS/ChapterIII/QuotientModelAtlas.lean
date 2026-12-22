module

public import ANNS.ChapterIII.QuotientModelRestrict
public import ANNS.ChapterIII.QuotientModelBranch

/-! # Analytic atlas on a free quotient. -/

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


/-- Push the local models of the source down an open projection. -/
theorem atlas [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (b : Atlas A) (e : IsLocalHomeomorph m) (hs : Surjective m) (a : Moves A m) :
    Atlas (target A e.isOpenMap hs) := by
  apply LocalEmbeddings.atlas
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨U,hx,n,f,hf⟩ := SteinFactor.atlas_iff_embeddings.mp b x
  obtain ⟨V,hy,s,k⟩ := branch e hx
  exact ⟨V,hy,n,_,(into_open (s.chart e hs a) k).presentation hf⟩

end ANNS.ChapterIII.SteinCover.QuotientModel
