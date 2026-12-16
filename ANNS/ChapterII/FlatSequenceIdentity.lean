module

public import ANNS.ChapterII.FlatSequenceCoefficient

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Pullback over the identity is the derived coefficient map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open SheafModules SheafModules.AbelianSupports OrderedCech OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext enough ANNS.ChapterII.sections_additive lemma_3_69

universe u
variable {X : TopCat.{u}} {U V : AbSheaf X} (a : U ⟶ V) (q : ℕ)

theorem pullSheaf_map (x : Comparison.Hs U q) :
    pullSheaf (𝟙 X) (G := V) a q x = Sheaf.H.map a q x := by
  have e : 𝟙 U ≫ a = identity U ≫ (push (𝟙 X)).map a := by ext W s; rfl
  have h := pullSheaf_square (𝟙 X) (identity U) (G' := V) a (𝟙 U) a e x
  rwa [Comparison.map_id,pullSheaf_id] at h

theorem supportedPull_map (Φ : Supports X) :
    supportedPull (𝟙 X) (G := V) (pulls_id Φ) a q = (AbelianSupports.H Φ q).map a := by
  have e : 𝟙 U ≫ a = identity U ≫ (push (𝟙 X)).map a := by ext W s; rfl
  have h := supportedPull_square (𝟙 X) (pulls_id Φ) (identity U) (G' := V) a (𝟙 U) a e q
  rwa [CategoryTheory.Functor.map_id,Category.id_comp,supportedPull_id,Category.id_comp] at h

end ANNS.ChapterII.LocalDeRham.LinearPull
