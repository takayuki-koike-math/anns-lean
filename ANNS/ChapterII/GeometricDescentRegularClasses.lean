module

public import ANNS.ChapterII.GeometricDescentClassification
public import ANNS.ChapterII.GeometricDescentGaugeCriterion

/-! # ANNS II.3.103. Smooth and holomorphic cocycle classes and the comparison with the continuous classification. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData (Datum DataClasses)
open CousinData.Vector (Model)

abbrev Presentations (B : Functions S) (r : ℕ) :=
  {c : Datum S (ComplexGL r) // IsRegular c.data B}

def presented (c : Presentations B r) := ofCocycle (sheafData c.val.data c.property)

variable (hB : Local B)

include hB in
theorem presented_eq (a b : Presentations B r) :
    presented a = presented b ↔ Related B a.val.data b.val.data :=
  (cocycle_eq _ _).trans (related_iff a.property b.property hB).symm

def relation (hB : Local B) (r : ℕ) : Setoid (Presentations B r) where
  r a b := Related B a.val.data b.val.data
  iseqv := {
    refl a := (presented_eq hB a a).mp rfl
    symm := fun {a b} h ↦ (presented_eq hB b a).mp ((presented_eq hB a b).mpr h).symm
    trans := fun {a b c} h k ↦ (presented_eq hB a c).mp (((presented_eq hB a b).mpr h).trans
      ((presented_eq hB b c).mpr k)) }

def RegularClasses (hB : Local B) (r : ℕ) := Quotient (relation hB r)

def regularClass (a : Presentations B r) : RegularClasses hB r :=
  Quotient.mk (relation hB r) a

def regularEquiv (hB : Local B) (r : ℕ) : RegularClasses hB r ≃ Cocycles (space B) r :=
  Equiv.ofBijective (Quotient.lift (s := relation hB r) presented
    (fun a b ↦ (presented_eq hB a b).mpr)) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      exact fun a b e ↦ Quotient.sound ((presented_eq hB a b).mp e)
    · intro z
      refine Quotient.inductionOn z ?_
      intro A
      exact ⟨regularClass hB ⟨datum A,hB.regular_cocycle A⟩,
        congrArg ofCocycle (recover_sheafData A _)⟩)

def modulesEquiv (hB : Local B) (r : ℕ) :
    Classes (space B) r ≃ RegularClasses hB r :=
  (classification _ r).trans (regularEquiv hB r).symm

theorem modulesEquiv_apply {M : Modules.Mod (space B)} (b : Frames M r) :
    modulesEquiv hB r (ofModule b.rank) =
      regularClass hB ⟨datum b.transition,hB.regular_cocycle b.transition⟩ := by
  rw [modulesEquiv,Equiv.trans_apply,classification_apply,Equiv.symm_apply_eq]
  exact congrArg ofCocycle (recover_sheafData _ _).symm

def toContinuous (hB : Local B) (r : ℕ) :
    RegularClasses hB r → DataClasses S (ComplexGL r) :=
  forgetRegularity B r ∘ regularEquiv hB r

theorem toContinuous_apply (a : Presentations B r) :
    toContinuous hB r (regularClass hB a) =
      Quotient.mk (CousinData.gaugeSetoid S _) a.val := asData_recover a.val.data a.property

def Smooth.classification (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] (r : ℕ) :
    Classes (space (smoothRing H S)) r ≃ RegularClasses (smooth_local H S) r :=
  modulesEquiv _ r

def holomorphicClassification (Ω : Opens ℂ) (r : ℕ) :
    Classes (space (Functions.holomorphic Ω)) r ≃ RegularClasses (holomorphic_local Ω) r :=
  modulesEquiv _ r

end ANNS.ChapterII.Ringed.GeometricDescent
