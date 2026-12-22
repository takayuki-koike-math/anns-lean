module

public import ANNS.ChapterIII.WeierstrassJunction

/-! # Combining local refinements over pairwise disjoint closed interfaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Relative

variable {X J : Type} [TopologicalSpace X] [T2Space X] {K : J → Set X} {I : J → Type}

theorem disjoint_cells (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j)
    (hk : ∀ j, IsClosed (K j)) (hd : ∀ {j k}, j ≠ k → Disjoint (K j) (K k))
    (T : ∀ j, Triangulation (K j) (I j)) :
    ∃ U : Triangulation X (Sigma I),
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  let e (j : J) : I j ↪ (Sigma I) := ⟨Sigma.mk j,fun _ _ he => by simpa using he⟩
  suffices he : ∀ j k (x : K j) (y : K k), x.val = y.val ↔
      extendWeight (e j) ((T j).homeomorph x).val =
        extendWeight (e k) ((T k).homeomorph y).val by
    obtain ⟨U,_,hu⟩ := glue_labels hl hc hk T e he
    exact ⟨U,hu⟩
  intro j k x y
  by_cases hjk : j = k
  · subst k
    constructor
    · intro h
      rw [show x = y from Subtype.ext h]
    intro h
    exact congrArg Subtype.val ((T j).homeomorph.injective (Subtype.ext (extendWeight_injective _ h)))
  refine iff_of_false (fun h => disjoint_left.mp (hd hjk) x.property
    (show x.val ∈ K k by rw [h]; exact y.property)) ?_
  intro h
  have hz : ((T j).homeomorph x).val = 0 := by
    funext i
    rw [← extendWeight_apply (e j) ((T j).homeomorph x).val i,h,extendWeight_zero]
    · rfl
    rintro ⟨u,hu⟩
    exact hjk (congrArg Sigma.fst hu).symm
  exact weight_ne (T := T j) (show (0 : ℝ) < 1 by norm_num) x (by rw [one_smul,hz])

theorem disjoint_union_cells (hl : LocallyFinite K) (hk : ∀ j, IsClosed (K j))
    (hd : ∀ {j k}, j ≠ k → Disjoint (K j) (K k))
    (T : ∀ j, Triangulation (K j) (I j)) :
    ∃ U : Triangulation (⋃ j, K j) (Sigma I), ∀ S : Set X,
      (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U (Subtype.val ⁻¹' S) := by
  let M := ⋃ j, K j
  let L (j : J) := (Subtype.val : M → X) ⁻¹' K j
  let f (j : J) : L j ≃ₜ K j :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,mem_iUnion.mpr ⟨j,y.property⟩⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have hc (x : M) : ∃ j, x ∈ L j := show ∃ j, x.val ∈ K j from mem_iUnion.mp x.property
  have he : ∀ {j k}, j ≠ k → Disjoint (L j) (L k) :=
    fun {_ _} h => disjoint_left.mpr fun _ hu hv => disjoint_left.mp (hd h) hu hv
  obtain ⟨U,hu⟩ := disjoint_cells (K := L) (hl.preimage_continuous continuous_subtypeVal)
    hc (fun j => (hk j).preimage continuous_subtypeVal) he (fun j => along (f j) (T j))
  exact ⟨U,fun S hs => hu _ (fun j => (hs j).preimage (f j))⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
