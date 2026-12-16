module

public import ANNS.ChapterII.DegreeOneRefinementTest

/-! # ANNS Exercise II.3(i). Local corrections and gluing on the coarse cover -/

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

variable (P : X.Presheaf AddCommGrpCat.{u}) (r : Refinement U V)
    (c : C P U 1) (b : C P V 0) {T D : Opens X}

theorem edge_res (j k : ι) (h : T ≤ D) (hj : D ≤ U j) (hk : D ≤ U k) :
    res P h (edge P U c j k hj hk) = edge P U c j k (h.trans hj) (h.trans hk) := by
  unfold edge part
  rw [res_res]

theorem edge_add (hc : coboundary P U 1 c = 0)
    (i j k : ι) (hi : T ≤ U i) (hj : T ≤ U j) (hk : T ≤ U k) :
    edge P U c i j hi hj + edge P U c j k hj hk = edge P U c i k hi hk := by
  have h := delta_one P U c i j k hi hj hk
  rw [hc] at h
  have hz : (0 : S P T) = _ := (map_zero _).symm.trans h
  exact sub_eq_zero.mp (by rw [hz]; abel)

theorem edge_pull (a d : κ) (ha : T ≤ V a) (hd : T ≤ V d) :
    edge P V (pull P r 1 c) a d ha hd =
      edge P U c (r.index a) (r.index d) (ha.trans (r.le a)) (hd.trans (r.le d)) := by
  unfold edge part
  change res P _ (res P (refine_le r ![a,d]) (c (r.index ∘ ![a,d]))) = _
  rw [res_res]
  exact part_congr P U c (by funext i; fin_cases i <;> rfl)

def patch (j : ι) (a : κ) : S P (U j ⊓ V a) :=
  point P V b a inf_le_right - edge P U c j (r.index a) inf_le_left (inf_le_right.trans (r.le a))

theorem patch_res (j : ι) (a : κ) (h : T ≤ U j ⊓ V a) :
    res P h (patch P r c b j a) = point P V b a (h.trans inf_le_right) -
      edge P U c j (r.index a) (h.trans inf_le_left) (h.trans (inf_le_right.trans (r.le a))) := by
  unfold patch point part
  rw [map_sub,res_res,edge_res]

theorem patch_compatible (hc : coboundary P U 1 c = 0)
    (hb : coboundary P V 0 b = pull P r 1 c) (j : ι) :
    TopCat.Presheaf.IsCompatible P (fun a ↦ U j ⊓ V a) (patch P r c b j) := by
  intro a d
  let L := (U j ⊓ V a) ⊓ (U j ⊓ V d)
  have hj : L ≤ U j := inf_le_left.trans inf_le_left
  have ha : L ≤ V a := inf_le_left.trans inf_le_right
  have hd : L ≤ V d := inf_le_right.trans inf_le_right
  have h := delta_zero P V b a d ha hd
  rw [hb,edge_pull] at h
  change res P inf_le_left (patch P r c b j a) = res P inf_le_right (patch P r c b j d)
  rw [patch_res,patch_res,← edge_add P c hc j (r.index a) (r.index d) hj
    (ha.trans (r.le a)) (hd.trans (r.le d)),h]
  abel

theorem inter_cover (hv : iSup V = ⊤) (T : Opens X) : T ≤ ⨆ a, T ⊓ V a := by
  rw [← inf_iSup_eq,hv]
  exact le_inf le_rfl le_top

variable (F : X.Sheaf AddCommGrpCat.{u})

theorem glue_patch (hv : iSup V = ⊤) (c : C F.obj U 1) (b : C F.obj V 0)
    (hc : coboundary F.obj U 1 c = 0) (hb : coboundary F.obj V 0 b = pull F.obj r 1 c) :
    ∃ s : ∀ j, S F.obj (U j), ∀ j a, res F.obj inf_le_left (s j) = patch F.obj r c b j a := by
  choose s hs using fun j ↦ (F.existsUnique_gluing' (fun a ↦ U j ⊓ V a) (U j)
    (fun _ ↦ homOfLE inf_le_left) (inter_cover hv _) _
    (patch_compatible F.obj r c b hc hb j)).exists
  exact ⟨s,hs⟩

end OrderedCech

end ANNS.ChapterII
