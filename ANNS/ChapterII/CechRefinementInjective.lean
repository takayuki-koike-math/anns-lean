module

public import ANNS.ChapterII.CechRefinementDescent

/-! # ANNS Exercise II.3(i) and (ii). Injectivity for refinements and the filtered colimit -/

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

variable (F : X.Sheaf AddCommGrpCat.{u}) (r : Refinement U V)

def vertices (s : ∀ j, S F.obj (U j)) : C F.obj U 0 :=
  fun t ↦ res F.obj (show meet U t ≤ U (t 0) from fun _ hx ↦ hx 0) (s (t 0))

theorem point_vertices (s : ∀ j, S F.obj (U j)) (j : ι) {T : Opens X} (hj : T ≤ U j) :
    point F.obj U (vertices F s) j hj = res F.obj hj (s j) := by
  unfold point part vertices
  rw [res_res]

theorem descent (hv : iSup V = ⊤) (c : C F.obj U 1) (b : C F.obj V 0)
    (hc : coboundary F.obj U 1 c = 0) (hb : coboundary F.obj V 0 b = pull F.obj r 1 c) :
    ∃ a : C F.obj U 0, coboundary F.obj U 0 a = c := by
  obtain ⟨s,hs⟩ := glue_patch r F hv c b hc hb
  have local_eq {T : Opens X} (a : κ) (ha : T ≤ V a) (j : ι) (hj : T ≤ U j) :
      res F.obj hj (s j) = point F.obj V b a ha -
        edge F.obj U c j (r.index a) hj (ha.trans (r.le a)) := by
    have hh := congrArg (res F.obj (le_inf hj ha)) (hs j a)
    rw [res_res,patch_res] at hh
    exact hh
  refine ⟨vertices F s,?_⟩
  funext t
  have e : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
  suffices ∀ j k, coboundary F.obj U 0 (vertices F s) ![j,k] = c ![j,k] by
    rw [e]
    apply this
  intro j k
  let T := meet U ![j,k]
  have hj : T ≤ U j := fun _ h ↦ h 0
  have hk : T ≤ U k := fun _ h ↦ h 1
  apply F.eq_of_locally_eq' (fun a ↦ T ⊓ V a) T (fun _ ↦ homOfLE inf_le_left) (inter_cover hv T)
  intro a
  have j' : T ⊓ V a ≤ U j := inf_le_left.trans hj
  have k' : T ⊓ V a ≤ U k := inf_le_left.trans hk
  change edge F.obj U (coboundary F.obj U 0 (vertices F s)) j k j' k' = edge F.obj U c j k j' k'
  rw [delta_zero,point_vertices,point_vertices,local_eq a inf_le_right,local_eq a inf_le_right,
    ← edge_add F.obj c hc j k (r.index a) j' k' (inf_le_right.trans (r.le a))]
  abel

theorem exercise_II_3_i (hv : iSup V = ⊤) : Function.Injective (pullH F.obj 1 r) := by
  apply injective_one (complex F.obj U) (complex F.obj V) (chainMap F.obj r)
  rintro x hx ⟨b,hb⟩
  obtain ⟨a,ha⟩ := descent F r hv x b (by rw [coboundary_eq]; exact hx)
    (by rw [coboundary_eq]; exact hb)
  rw [coboundary_eq] at ha
  exact ⟨a,ha⟩

set_option maxHeartbeats 1100000 in
theorem exercise_II_3_ii (hu : iSup U = ⊤) : Function.Injective (leg F.obj 1 hu) := by
  have hi (A : Cover X) : Function.Injective (colimit.ι (diagram F.obj 1) A) := by
    intro x y h
    obtain ⟨B,i,j,he⟩ := Concrete.colimit_exists_of_rep_eq.{u,u,u} (diagram F.obj 1) _ _ h
    rw [Subsingleton.elim j i] at he
    exact exercise_II_3_i F (Cover.choose i) B.total he
  intro x y he
  rw [leg,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at he
  exact exercise_II_3_i F (Cover.fromFamily hu) (Cover.ofFamily U hu).total (hi (Cover.ofFamily U hu) he)

end OrderedCech

end ANNS.ChapterII
