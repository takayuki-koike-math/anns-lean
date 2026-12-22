import ANNS.ChapterIII.EhresmannObstruction

open Function TopologicalSpace ANNS.ChapterIII.EllipticVariation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section

example : IsProperMap project ∧ Surjective project ∧ surface.Regular parameter project ∧
    ∀ x, Surjective (push x) := ⟨proper,onto,regular,submersion⟩

example (x : Total) (c : ℂ) : ∃ U : Opens Total,x ∈ U ∧ ∃ s : ∀ z,TX.V z,
    ∀ y ∈ U,TX.data.Good s y ∧ push y (s y) = direction c (project y) :=
  local_lift x c

example : ∃ W : Opens base,center ∈ W ∧ ∃ s : ∀ x,TX.V x,
    TX.data.IsSmoothSection (inverse W) (fun x => s x.val) ∧
    (∀ x ∈ inverse W,push x (s x) = direction 1 (project x)) ∧
    ∃ x ∈ project ⁻¹' {center},¬TX.data.Good s x := by
  obtain ⟨W,hW,_,_,_,P,_,d,l,e⟩ := glued_lift one_ne_zero
  exact ⟨W,hW,glue P 1,d,l,e⟩

example (W : Opens base) (h : center ∈ W) :
    ¬ ∃ s : ∀ x : inverse W,TX.V x.val,TX.data.IsSection (inverse W) s ∧
      ∀ x : inverse W,push x.val (s x) = direction 1 (project x.val) :=
  no_full_preimage W h
