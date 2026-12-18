module

public import Oka.RegularAdjacent
public import Oka.StalkFlat

/-! Only the first length(l) higher degrees above q need to be tested for weak regularity or flatness. These sufficient conditions require no properness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

theorem compare_of_weak (h : Resolves u M c p l)
    (t : ∀ j, q < j → j ≤ q + l.length → Weak D c p (Parameter.image u M j) l) :
    Function.Bijective (Adic.compare u M q c p l) := by
  induction l generalizing M with
  | nil => exact compare_of_stagewise u M q c p h trivial
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    rw [List.length_cons] at t
    have v (j : ℕ) (a : q ≤ j) (b : j ≤ q + l.length) :
        Function.Surjective (pushMap u j c p (proj u M z)) :=
      (factor_onto u M j c p hz).mpr (weak_head c p (t (j+1) (by omega) (by omega)))
    have e := v q le_rfl (by omega)
    have i := ih (fibre u M z) hl (fun j a b =>
      ((image_cons u M j c p hz (v j a.le b)).mp (t j a (by omega))).2)
    exact ⟨cons_kernel u M q c p hz e i.1,(onto_iff u M q c p _).2
      (cons_onto u M q c p e ((onto_iff u _ q c p _).1 i.2))⟩

theorem compare_of_flat (h : Resolves u M c p l) (r : BaseRegular D p l)
    (t : ∀ j, q < j → j ≤ q + l.length → LocalRank.FlatAt D c (Parameter.image u M j) p) :
    Function.Bijective (Adic.compare u M q c p l) :=
  compare_of_weak u M q c p h (fun j a b => flat_weak D c p r (t j a b))
end Oka.Grauert.RegularSequence
