module

public import ANNS.ChapterI.LineClosed

/-! # The exponential connecting class of transition functions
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

theorem integer_value {U : Set X} (h : IsPreconnected U)
    {f : X → ℂ} (hc : ContinuousOn f U) (he : ∀ x ∈ U,Exp (f x) = 1) :
    ∃ m : ℤ,∀ x ∈ U,f x = m := by
  rcases U.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · exact ⟨0,fun _ h ↦ h.elim⟩
  obtain ⟨m,hm⟩ := (exp_one_iff _).mp (he y hy)
  exact ⟨m,fun _ hx ↦ (integral_on h hc he hx hy).trans hm⟩

/-- The normalized logarithmic coboundary, using exp(2πiz). -/
def Rep (a : Data P) (n : Cycles P) : Prop :=
  ∃ L : ι → ι → X → ℂ,(∀ i j,ContinuousOn (L i j) (P.U i ∩ P.U j)) ∧
    (∀ i j x,x ∈ P.U i → x ∈ P.U j → Exp (L i j x) = a.z i j x) ∧
    ∀ i j k x,x ∈ P.U i → x ∈ P.U j → x ∈ P.U k →
      L j k x - L i k x + L i j x = (tripleAt n.val i j k : ℂ)

theorem exists_rep (a : Data P) : ∃ n : Cycles P,Rep a n := by
  choose L hc he using fun i j ↦ logarithm_on (P.pair i j) (a.cont i j)
  have h (i j k : ι) : ∃ m : ℤ,∀ x ∈ P.U i ∩ P.U j ∩ P.U k,
      L j k x - L i k x + L i j x = m := by
    apply integer_value (P.triple i j k)
    · exact (((hc j k).mono (t := P.U i ∩ P.U j ∩ P.U k) (fun _ hx ↦ ⟨hx.1.2,hx.2⟩)).sub
        ((hc i k).mono (t := P.U i ∩ P.U j ∩ P.U k) (fun _ hx ↦ ⟨hx.1.1,hx.2⟩))).add ((hc i j).mono inter_subset_left)
    · rintro x ⟨⟨hi,hj⟩,hk⟩
      rw [exp_add,exp_sub,he j k x ⟨hj,hk⟩,he i k x ⟨hi,hk⟩,he i j x ⟨hi,hj⟩,
        ← a.law i j k x hi hj hk,div_mul_eq_mul_div,mul_comm,div_self']
  choose m hm using h
  have H (i j k l : ι) (x : X) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hk : x ∈ P.U k)
      (hl : x ∈ P.U l) : m j k l - m i k l + m i j l - m i j k = 0 := by
    suffices (m j k l : ℂ) - m i k l + m i j l - m i j k = 0 by exact_mod_cast this
    rw [← hm _ _ _ x ⟨⟨hj,hk⟩,hl⟩,← hm _ _ _ x ⟨⟨hi,hk⟩,hl⟩,← hm _ _ _ x ⟨⟨hi,hj⟩,hl⟩,
      ← hm _ _ _ x ⟨⟨hi,hj⟩,hk⟩]
    abel
  refine ⟨ofClosed m H,L,hc,fun i j x hi hj ↦ he i j x ⟨hi,hj⟩,?_⟩
  intro i j k x hi hj hk
  change _ = (tripleAt (mkTriple P m) i j k : ℂ)
  rw [tripleAt_mk m hi hj hk]
  exact hm i j k x ⟨⟨hi,hj⟩,hk⟩

theorem realize [MetrizableSpace X] (n : Cycles P) : ∃ a : Data P,Rep a n := by
  obtain ⟨ρ,hρ⟩ := partition P.op P.cover
  let L := fun i j ↦ avg ρ (fun k _ ↦ (tripleAt n.val k i j : ℂ))
  have hc (i j : ι) : ContinuousOn (L i j) (P.U i ∩ P.U j) :=
    avg_cont P.op hρ (fun _ ↦ continuousOn_const)
  have h (i j k : ι) (x : X) (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hk : x ∈ P.U k) :
      L j k x - L i k x + L i j x = (tripleAt n.val i j k : ℂ) := by
    unfold L
    rw [avg_sub,avg_add]
    apply avg_eq hρ
    intro l hl
    have eq := closed n hl hi hj hk
    exact_mod_cast (show tripleAt n.val l j k - tripleAt n.val l i k +
      tripleAt n.val l i j = tripleAt n.val i j k by omega)
  refine ⟨⟨fun i j x ↦ Exp (L i j x),fun i j ↦ continuous_Exp.comp_continuousOn (hc i j),?_⟩,
    L,hc,fun _ _ _ _ _ ↦ rfl,h⟩
  intro i j k x hi hj hk
  have e := congrArg Exp (h i j k x hi hj hk)
  rw [exp_add,exp_sub,exp_int,div_mul_eq_mul_div,div_eq_one,mul_comm] at e
  exact e

end ANNS.LineClass
