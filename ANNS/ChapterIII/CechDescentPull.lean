module

public import ANNS.ChapterIII.CechDescentEquations

/-! # ANNS III.2.161, (218). Descent along an arbitrary refinement -/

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


variable (r : Refinement U V)

def refineArray (B : ArrayOf K U) : ArrayOf K V :=
  fun a b => pull (ab (K.X a)).obj r b (B a b)

theorem pull_aug (M : SheafOfModules.{0} R) (s : (Γ R).obj M) :
    pull (ab M).obj r 0 (aug M U s) = aug M V s :=
  ConcreteCategory.congr_hom (augmentation_refine (ab M) r) s

theorem Eqs.refine {B : ArrayOf K U} {v : C (K.X i) U (n+1)}
    {f : (Γ R).obj (K.X (j+1))} (e : Eqs B i n v j f) :
    Eqs (refineArray r B) i n (pull (ab (K.X i)).obj r (n+1) v) j f := by
  constructor
  · exact (d_pull (F := ab (K.X i)) r (B i n)).trans (congrArg _ e.first)
  · intro a b ha hb
    exact (d_pull (F := ab (K.X (a+1))) r (B (a+1) b)).trans
      ((congrArg _ (e.middle a b ha hb)).trans
        (cm_pull r ((Underlying.forgetAb R).map (K.d a (a+1))) (B a (b+1))).symm)
  · exact (cm_pull r ((Underlying.forgetAb R).map (K.d j (j+1))) (B j 0)).trans
      ((congrArg _ e.last).trans (pull_aug r _ _))

/-- The smaller cover need not be Leray. -/
theorem shrink_steps {M : SheafOfModules.{0} R} {a : M ⟶ K.X 0}
    {z : C M U (n+1)} {s : (Γ R).obj (K.cycles (n+1))}
    (st : Steps K U 0 n (push U a (n+1) z) n s) :
    ∃ B : ArrayOf K U, Eqs (refineArray r B) 0 n
      (push V a (n+1) (pull (ab M).obj r (n+1) z)) n
      ((Γ R).map (K.iCycles (n+1)) s) := by
  obtain ⟨B,h⟩ := of_steps st (zero_add n)
  refine ⟨B,?_⟩
  unfold push
  rw [cm_pull]
  exact h.refine r

end ANNS.ChapterIII.CechLadder
