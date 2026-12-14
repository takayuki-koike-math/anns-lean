module

public import ANNS.ChapterI.LineConnecting

/-! # Integral coboundaries are exactly changes of line frames
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
variable {P : Good X ι} {a b : Data P} {n n' : Cycles P}

theorem pair_connected (P : Good X ι) (i j : ι) : IsPreconnected (P.U i ∩ P.U j) := by
  rcases (P.U i ∩ P.U j).eq_empty_or_nonempty with h|h
  · rw [h];exact isPreconnected_empty
  let := P.pair i j h
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem same_of_direct (ha : Rep a n) (hb : Rep b n') (h : Direct a b) : toH n = toH n' := by
  obtain ⟨L,hL,eL,rL⟩ := ha
  obtain ⟨M,hM,eM,rM⟩ := hb
  obtain ⟨d,hd,rel⟩ := h
  choose D hD eD using fun i ↦ logarithm_on (fun _ ↦ P.single i) (hd i)
  have hm (i j : ι) : ∃ z : ℤ,∀ x ∈ P.U i ∩ P.U j,
      D i x + L i j x - (M i j x + D j x) = z := by
    apply integer_value (pair_connected P i j)
    · exact (((hD i).mono inter_subset_left).add (hL i j)).sub
        ((hM i j).add ((hD j).mono inter_subset_right))
    · rintro x ⟨hi,hj⟩
      rw [exp_sub,exp_add,exp_add,eD _ _ hi,eL _ _ x hi hj,eM _ _ x hi hj,eD _ _ hj,
        div_eq_one,rel i j x hi hj]
  choose m em using hm
  apply (class_eq _ _).mpr
  refine ⟨m,?_⟩
  intro i j k x hi hj hk
  suffices (tripleAt n.val i j k : ℂ) - tripleAt n'.val i j k =
      (m j k : ℂ) - m i k + m i j by exact_mod_cast this
  rw [← em _ _ x ⟨hj,hk⟩,← em _ _ x ⟨hi,hk⟩,← em _ _ x ⟨hi,hj⟩,
    ← rL i j k x hi hj hk,← rM i j k x hi hj hk]
  abel

theorem direct_of_same [MetrizableSpace X] (ha : Rep a n) (hb : Rep b n')
    (h : toH n = toH n') : Direct a b := by
  obtain ⟨ρ,hρ⟩ := partition P.op P.cover
  obtain ⟨L,hL,eL,rL⟩ := ha
  obtain ⟨M,hM,eM,rM⟩ := hb
  obtain ⟨m,hm⟩ := (class_eq _ _).mp h
  let A := fun i j x ↦ M i j x - L i j x + (m i j : ℂ)
  have hc (i j : ι) : ContinuousOn (A i j) (P.U i ∩ P.U j) :=
    ((hM i j).sub (hL i j)).add continuousOn_const
  have he (i j k : ι) (x : X) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hk : x ∈ P.U k) :
      A i k x - A j k x = A i j x := by
    have e : (tripleAt n.val i j k : ℂ) - tripleAt n'.val i j k =
        (m j k : ℂ) - m i k + m i j := by exact_mod_cast hm i j k x hi hj hk
    rw [← rL _ _ _ x hi hj hk,← rM _ _ _ x hi hj hk] at e
    unfold A
    linear_combination e
  obtain ⟨B,hB,eB⟩ := split_additive P.op hρ hc he
  refine ⟨fun i x ↦ Exp (B i x),fun i ↦ continuous_Exp.comp_continuousOn (hB i),?_⟩
  intro i j x hi hj
  have e := congrArg Exp (eB i j x hi hj)
  unfold A at e
  rw [exp_sub,exp_add,exp_int,mul_one,exp_sub,eM _ _ x hi hj,eL _ _ x hi hj,
    div_eq_div_iff_mul_eq_mul] at e
  exact e

theorem compare [MetrizableSpace X] (ha : Rep a n) (hb : Rep b n') :
    a.ordinary = b.ordinary ↔ toH n = toH n' :=
  gauge_iff.trans ⟨same_of_direct ha hb,direct_of_same ha hb⟩

end ANNS.LineClass
