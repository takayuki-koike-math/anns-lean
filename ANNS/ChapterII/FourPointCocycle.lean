module

public import ANNS.ChapterII.FourPointCover

/-! # ANNS Exercise II.3(iii). An explicit nonzero class on a two-member cover -/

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


namespace FourPoint

theorem closed : coboundary F.obj V 1 cocycle = 0 := by
  funext t
  have e : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  suffices ∀ i j k, coboundary F.obj V 1 cocycle ![i,j,k] = 0 by
    rw [e]
    apply this
  intro i j k
  let T := meet V ![i,j,k]
  have hi : T ≤ V i := fun _ h ↦ h 0
  have hj : T ≤ V j := fun _ h ↦ h 1
  have hk : T ≤ V k := fun _ h ↦ h 2
  refine (res_id F.obj _).symm.trans ((delta_one F.obj V cocycle i j k hi hj hk).trans ?_)
  apply Subtype.ext
  funext x
  change (weight k x.val - weight j x.val) - (weight k x.val - weight i x.val) +
    (weight j x.val - weight i x.val) = 0
  abel

def value (i j : Bool) : Z.group (V i) → ℤ := fun s ↦ s.val ⟨pt j,contains i j⟩

theorem same (i : Bool) (s : Z.group (V i)) : value i false s = value i true s :=
  (s.property i (contains_pole i) false (contains i false)).symm.trans
    (s.property i (contains_pole i) true (contains i true))

theorem not_boundary : ¬ ∃ b : C F.obj V 0, coboundary F.obj V 0 b = cocycle := by
  rintro ⟨b,hb⟩
  let T := V false ⊓ V true
  have eq := delta_zero F.obj V b false true (inf_le_left : T ≤ V false) inf_le_right
  rw [hb,← point_res F V,← point_res F V b false] at eq
  let s := fun i ↦ point F.obj V b i le_rfl
  have diff (j : Bool) : weight true (pt j) - weight false (pt j) =
      value true j (s true) - value false j (s false) :=
    congrArg (fun t : Z.group T ↦ t.val ⟨pt j,contains false j,contains true j⟩) eq
  have hz := diff false
  rw [same,same false,← diff true] at hz
  norm_num [weight,pt] at hz

theorem nonzero : ∃ z : group F.obj 1 V, z ≠ 0 := by
  apply nontrivial_one (complex F.obj V) cocycle
  · have h := closed
    rw [coboundary_eq] at h
    exact h
  · rintro ⟨b,hb⟩
    exact not_boundary ⟨b,by rw [coboundary_eq]; exact hb⟩

end FourPoint

end OrderedCech

end ANNS.ChapterII
