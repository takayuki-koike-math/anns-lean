module

public import ANNS.ChapterI.SphereLowDimension
public import ANNS.ChapterI.SphereCircleHurewicz

/-! # ANNS I.7.17 — integral homology of every positive-dimensional sphere
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.Spheres

open ANNS.AlgebraicTopology CategoryTheory.Limits Metric


/-- The degree-one winding isomorphism transported to the real Euclidean circle. -/
def degreeOne : H 1 1 ≅ Z :=
  singularHomologyIsoOfHomotopyEquiv circleCoordinates.symm.toHomotopyEquiv Z 1 ≪≫
    (circleH1.toIntLinearEquiv.trans ULift.moduleEquiv.symm).toModuleIso

/-- A choice of generator obtained by iterating the actual connecting maps. -/
def topDegree (n : ℕ) : H (n+1) (n+1) ≅ Z :=
  Nat.rec (motive := fun m ↦ H (m+1) (m+1) ≅ Z) degreeOne
    (fun m ih ↦ suspension (m+2) (m+1) (Nat.succ_ne_zero _) ≪≫ ih) n

theorem off_degree (n q : ℕ) (hq : q ≠ 0) (hne : q ≠ n) : IsZero (H n q) := by
  induction n generalizing q with
  | zero => exact zero_sphere_vanishing q hq
  | succ n ih =>
    match q with
    | 0 => contradiction
    | 1 => exact higher_one_zero n (by omega)
    | q+2 =>
      exact (ih (q+1) (Nat.succ_ne_zero _) (by omega)).of_iso
        (suspension (n+1) (q+1) (Nat.succ_ne_zero _))

def Formula (n : ℕ) : Prop :=
  ∀ q : ℕ, ((q = 0 ∨ q = n) → Nonempty (H n q ≅ Z)) ∧
    (q ≠ 0 → q ≠ n → IsZero (H n q))

/-- ANNS (19), with the literal Euclidean sphere and actual integral singular homology. -/
theorem integral_formula (n : ℕ) (hn : 1 ≤ n) : Formula n := by
  intro q
  refine ⟨?_,off_degree n q⟩
  rintro (rfl|rfl)
  · exact ⟨degreeZero n (by omega)⟩
  · cases q with
    | zero => omega
    | succ m => exact ⟨topDegree m⟩

theorem mini_exercise_7_17_i : Formula 1 := integral_formula 1 le_rfl

theorem mini_exercise_7_17_iv (n : ℕ) (hn : 1 ≤ n) (h : Formula n) : Formula (n+1) := by
  intro q
  refine ⟨?_,?_⟩
  · rintro (rfl|hq)
    · exact ⟨degreeZero _ (by omega)⟩
    · subst q
      obtain ⟨e⟩ := (h n).1 (Or.inr rfl)
      exact ⟨suspension (n+1) n (by omega) ≪≫ e⟩
  · intro hq hne
    match q with
    | 0 => contradiction
    | 1 => exact higher_one_zero n (by omega)
    | q+2 =>
      exact ((h (q+1)).2 (by omega) (by omega)).of_iso (suspension (n+1) _ (by omega))

end ANNS.Spheres
