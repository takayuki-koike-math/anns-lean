module

public import ANNS.ChapterI.SimplexStandardCoordinates

/-! # The actual integration-simplex faces are the standard simplicial faces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Convexity

namespace ANNS.SimplexCurrents

theorem toStandard_face (n : ℕ) (i : Fin (n+2)) (x : simplex n) :
    toStandard (n+1) ⟨face n i x.val,face_mem n i x.property⟩=(toStandard n x).map i.succAbove := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  rw [toStandard_weights,barycentric_face,StdSimplex.weights_map]
  induction j using i.succAboveCases with
  | x =>
    rw [Fin.insertNth_apply_same,Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j,hj⟩
    exact Fin.succAbove_ne i j hj
  | p j =>
    rw [Fin.insertNth_apply_succAbove,Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
    rfl

theorem fromStandard_face (n : ℕ) (i : Fin (n+2)) (w : StdSimplex ℝ (Fin (n+1))) :
    fromStandard (n+1) (w.map i.succAbove)=
      ⟨face n i (fromStandard n w).val,face_mem n i (fromStandard n w).property⟩ := by
  apply (standardHomeomorph (n+1)).injective
  change toStandard (n+1) (fromStandard (n+1) (w.map i.succAbove))=
    toStandard (n+1) ⟨face n i (fromStandard n w).val,face_mem n i (fromStandard n w).property⟩
  rw [toStandard_fromStandard,toStandard_face,toStandard_fromStandard]

end ANNS.SimplexCurrents
