module

public import ANNS.ChapterIII.CechResolutionRows

/-! # ANNS III.2.161, (218). Simultaneous equations for A.1.5 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.CechLadder

open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.CechSign
open HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {X : TopCat.{0}} {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {K : CochainComplex (SheafOfModules.{0} R) ℕ}
    {i n j : ℕ}


abbrev ArrayOf (K : CochainComplex (SheafOfModules.{0} R) ℕ) (U : ι → Opens X) :=
  ∀ a b : ℕ, C (K.X a) U b

abbrev δ (K : CochainComplex (SheafOfModules.{0} R) ℕ) (U : ι → Opens X) (i n : ℕ) :=
  OrderedCech.Comparison.d (ab (K.X i)) U n

abbrev dd (K : CochainComplex (SheafOfModules.{0} R) ℕ) (U : ι → Opens X) (i n : ℕ) :=
  push U (K.d i (i+1)) n

structure Eqs (B : ArrayOf K U) (i n : ℕ) (v : C (K.X i) U (n+1))
    (j : ℕ) (f : (Γ R).obj (K.X (j+1))) : Prop where
  first : δ K U i n (B i n) = v
  middle : ∀ a b : ℕ, i ≤ a → a+b+1=j →
    δ K U (a+1) b (B (a+1) b) = dd K U a (b+1) (B a (b+1))
  last : dd K U j 0 (B j 0) = aug (K.X (j+1)) U f

variable {v : C (K.X i) U (n+1)} {s : (Γ R).obj (K.cycles (j+1))}

theorem of_steps (st : Steps K U i n v j s) (e : i+n=j) :
    ∃ B : ArrayOf K U, Eqs B i n v j ((Γ R).map (K.iCycles (j+1)) s) := by
  classical
  induction st with
  | @last i v b s hb he =>
    let B : ArrayOf K U := Function.update 0 i (Function.update 0 0 b)
    refine ⟨B,?_,fun a b' _ _ => by omega,?_⟩
    · simpa only [B,Function.update_self] using hb
    · simpa only [B,Function.update_self] using he
  | @more i n j v b s hb _ ih =>
    obtain ⟨B,k⟩ := ih (by omega)
    let A : ArrayOf K U := Function.update B i (Function.update 0 (n+1) b)
    refine ⟨A,?_,?_,?_⟩
    · simpa only [A,Function.update_self] using hb
    · intro a c ha hc
      by_cases h : a = i
      · have eq : c = n := by omega
        subst a c
        simpa only [A,Function.update_of_ne (Nat.succ_ne_self i), Function.update_self] using k.first
      · simpa only [A,Function.update_of_ne h,Function.update_of_ne (show a+1 ≠ i by omega)]
          using k.middle a c (by omega) hc
    · simpa only [A,Function.update_of_ne (show j ≠ i by omega)] using k.last

theorem to_steps {B : ArrayOf K U}
    (e : i+n=j) (k : Eqs B i n v j ((Γ R).map (K.iCycles (j+1)) s)) :
    Steps K U i n v j s := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at e
    subst j
    exact Steps.last (B i 0) k.first k.last
  | succ n ih =>
    refine Steps.more (B i (n+1)) k.first (ih (by omega) ⟨k.middle i n le_rfl (by omega),?_,k.last⟩)
    exact fun a c ha hc => k.middle a c (by omega) hc

end ANNS.ChapterIII.CechLadder
