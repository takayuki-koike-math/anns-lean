module

public import ANNS.ChapterII.RingedGerms

/-! # II.3.90–91 and II.3.97. Function sheaves as complex locally ringed spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

namespace Functions
variable {X : TopCat.{0}} (P : Functions X)

abbrev lrs := locallyRinged X P.sheaf P.stalk_local

theorem maximal_ideal (x : X) (a : P.presheaf.stalk x) :
    let := P.stalk_local x
    a ∈ IsLocalRing.maximalIdeal (P.presheaf.stalk x) ↔ P.eval x a = 0 :=
  (not_congr (P.unit_iff x a)).trans not_not

theorem residue_of_eval (x : X) (a : P.presheaf.stalk x) :
    P.lrs.Γevaluation x (P.scalar (P.eval x a)) = P.lrs.residue x a := by
  let b := P.presheaf.germ ⊤ x trivial (P.scalar (P.eval x a))
  change P.lrs.residue x b = P.lrs.residue x a
  rw [← sub_eq_zero,← map_sub,remark_3_91]
  apply (P.maximal_ideal x _).mpr
  rw [map_sub]
  exact sub_eq_zero.mpr (P.eval_germ ⊤ x trivial (P.scalar (P.eval x a)))

def object : LocRingSpC where
  space := P.lrs
  scalar := P.scalar
  residue_surj x := by
    intro y
    obtain ⟨a,rfl⟩ := P.lrs.residue_surjective x y
    exact ⟨_,P.residue_of_eval x a⟩

theorem value_point {U : Opens X} (x : U) (s : P.ring U) :
    P.object.value (U := U) x s = s.val x := by
  let a := P.presheaf.germ U x.val x.property s
  apply (P.object.residueEquiv x.val).injective
  refine ((P.object.residueEquiv x.val).apply_symm_apply _).trans ?_
  exact (P.residue_of_eval x.val a).symm.trans
    (congrArg (fun z ↦ P.lrs.Γevaluation x.val (P.scalar z))
      (P.eval_germ U x.val x.property s))

end Functions
end ANNS.ChapterII.Ringed
