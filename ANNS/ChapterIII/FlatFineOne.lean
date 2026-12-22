module

public import ANNS.ChapterII.UnderlyingComparison
public import ANNS.ChapterII.FineSoft
public import ANNS.ChapterII.PairwiseGluing
public import ANNS.ChapterIII.FiberCechDegreeOne

/-! # ANNS V.4.7. Splitting on all pairwise overlaps of an arbitrary cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS.ChapterII OrderedCech OrderedCech.Comparison FiberExpansion
open SheafModules
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
variable {Y : TopCat.{0}} {J : Type} {U : J → Opens Y}

theorem split_acyclic (F : AbSheaf Y) (cover : iSup U = ⊤) (hF : Subsingleton (Hs F 1))
    (a : ∀ i j, S F.obj (U i ⊓ U j))
    (closed : ∀ i j k (W : Opens Y) (f : W ≤ U i) (g : W ≤ U j) (h : W ≤ U k),
      res F.obj (le_inf g h) (a j k) - res F.obj (le_inf f h) (a i k) +
        res F.obj (le_inf f g) (a i j) = 0) :
    ∃ b : ∀ i, S F.obj (U i), ∀ i j, res F.obj inf_le_right (b j) -
      res F.obj inf_le_left (b i) = a i j := by
  let z := CechOne.pairs F U a
  have hz : d F U 1 z = 0 := by
    apply (CechOne.closed_iff _).mpr
    intro i j k W f g h
    unfold z
    rw [CechOne.pairs_apply,CechOne.pairs_apply,CechOne.pairs_apply]
    exact closed i j k W f g h
  have he : cl z hz = 0 := degree_one_inj F cover (hF.elim _ _)
  obtain ⟨b,hb⟩ := (cl_zero_iff z hz).mp he
  refine ⟨fun i => point F.obj U b i le_rfl,?_⟩
  intro i j
  have e := congrArg (fun v => edge F.obj U v i j (show U i ⊓ U j ≤ _ from inf_le_left)
    inf_le_right) hb
  dsimp only [d,z] at e
  rw [delta_zero,CechOne.pairs_apply,res_id] at e
  unfold point part
  rw [res_res,res_res]
  exact e

variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{0}} (M : SheafOfModules.{0} R)
variable [T2Space Y] [ParacompactSpace Y]

theorem split_fine (cover : iSup U = ⊤) (hf : IsFine R M)
    (a : ∀ i j, Sec R M (U i ⊓ U j))
    (closed : ∀ i j k (W : Opens Y) (f : W ≤ U i) (g : W ≤ U j) (h : W ≤ U k),
      MayerVietoris.res R M (le_inf g h) (a j k) - MayerVietoris.res R M (le_inf f h) (a i k) +
        MayerVietoris.res R M (le_inf f g) (a i j) = 0) :
    ∃ b : ∀ i, Sec R M (U i), ∀ i j, MayerVietoris.res R M inf_le_right (b j) -
      MayerVietoris.res R M inf_le_left (b i) = a i j := by
  have hz : IsZero ((Underlying.D R 1).obj M) :=
    (proposition_3_63_iii R M hf).2 1 Nat.one_pos
  have : Subsingleton ((Underlying.D R 1).obj M) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact split_acyclic ((Underlying.forgetAb R).obj M) cover
    (Underlying.compare M 1).surjective.subsingleton a closed

end ANNS.ChapterIII.FlatPrimitive
