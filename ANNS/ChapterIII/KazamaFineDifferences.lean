module

public import ANNS.ChapterIII.KazamaTopObstruction
public import ANNS.ChapterII.UnderlyingComparison
public import ANNS.ChapterII.FineSoft
public import ANNS.ChapterII.PairwiseGluing

/-! # ANNS III.2.203. Surjectivity of the difference map on a two-set cover for fine modules -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext
variable {Y : TopCat.{0}} (F : AbSheaf Y) {U V : Opens Y}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{0}} (M : SheafOfModules.{0} R)
variable [T2Space Y] [ParacompactSpace Y]

theorem split_fine (c : U ⊔ V = ⊤) (hf : IsFine R M)
    (s : Sec R M (U ⊓ V)) :
    ∃ (l : Sec R M U) (r : Sec R M V), MayerVietoris.res R M (inf_le_right : U ⊓ V ≤ V) r -
      MayerVietoris.res R M (inf_le_left : U ⊓ V ≤ U) l = s := by
  have hz : IsZero ((Underlying.D R 1).obj M) :=
    (proposition_3_63_iii R M hf).2 1 Nat.one_pos
  have : Subsingleton ((Underlying.D R 1).obj M) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact split_two ((Underlying.forgetAb R).obj M) c (Underlying.compare M 1).surjective.subsingleton s

end ANNS.ChapterIII.Kazama.Potentials
