module

public import ANNS.ChapterII.CechPrismIndices
public import ANNS.ChapterII.CechLowDegree

/-! # ANNS II.3.76. Homotopy and independence of the refinement map -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

variable (P : X.Presheaf AddCommGrpCat.{u}) (r s : Refinement U V)

def prism {n : ℕ} (j : Fin (n+1)) : C P U (n+1) →ₗ[ℤ] C P V n where
  toFun c t := part P U c (mix r s j t) (mix_le r s j t)
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by funext t; exact map_zsmul _ _ _

set_option maxHeartbeats 1800000

def prismHomotopy :
    SimplicialObject.Homotopy (oppositeMap P r) (oppositeMap P s) where
  h j := (ModuleCat.ofHom (prism P r s j)).op
  h_zero_comp_δ_zero n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s 0 t) (meet_le U (0 : Fin (n+2)).succAbove (mix r s 0 t)) _).trans
      (part_congr P U c (mix_start r s n t))
  h_last_comp_δ_last n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s (Fin.last n) t) (meet_le U (Fin.last (n+1)).succAbove (mix r s (Fin.last n) t)) _).trans
      (part_congr P U c (mix_finish r s n t))
  h_succ_comp_δ_castSucc_of_lt i j h := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s j.succ t) (meet_le U i.castSucc.succAbove (mix r s j.succ t)) _).trans
      ((part_congr P U c (mix_early r s i j h t)).trans (res_res P (meet_le V i.succAbove t)
      (mix_le r s j (t ∘ i.succAbove)) _).symm)
  h_succ_comp_δ_castSucc_succ j := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s j.succ t) (meet_le U j.castSucc.succ.succAbove (mix r s j.succ t)) _).trans
      ((part_congr P U c (mix_middle r s j t)).trans (res_res P (mix_le r s j.castSucc t) (meet_le U j.castSucc.succ.succAbove (mix r s j.castSucc t)) _).symm)
  h_castSucc_comp_δ_succ_of_lt i j h := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s j.castSucc t) (meet_le U i.succ.succAbove (mix r s j.castSucc t)) _).trans
      ((part_congr P U c (mix_late r s i j h t)).trans (res_res P (meet_le V i.succAbove t)
      (mix_le r s j (t ∘ i.succAbove)) _).symm)
  h_comp_σ_castSucc_of_le i j h := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s j t) (meet_le U i.castSucc.predAbove (mix r s j t)) _).trans
      ((part_congr P U c (mix_repeat_early r s i j h t)).trans (res_res P (meet_le V i.predAbove t)
      (mix_le r s j.succ (t ∘ i.predAbove)) _).symm)
  h_comp_σ_succ_of_lt i j h := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (mix_le r s j t) (meet_le U i.succ.predAbove (mix r s j t)) _).trans
      ((part_congr P U c (mix_repeat_late r s i j h t)).trans (res_res P (meet_le V i.predAbove t)
      (mix_le r s j.castSucc (t ∘ i.predAbove)) _).symm)

def refinementHomotopy : Homotopy (chainMap P r) (chainMap P s) :=
  (prismHomotopy P r s).toChainHomotopy.unop

theorem independent (n : ℕ) : onH P r n = onH P s n :=
  (refinementHomotopy P r s).homologyMap_eq n

end OrderedCech

end ANNS.ChapterII
