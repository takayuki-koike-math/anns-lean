module

public import Oka.OpenExcisionComplex

/-! On an open containing the support all cocycles extend, and a cocycle bounding on the open already bounds on the whole set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OpenExcision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (U : Opens X)

open Cartan Resolution Cech
variable (J : InjectiveResolution M) (q : ℕ)
variable {V P : Opens X}

abbrev prev := J.cocomplex.d (q-1) q

theorem boundary_iff (z : Sec (syz J q) V) :
    Boundary J q z ↔ ∃ y, action (prev J q) V y = action (inc J q) V z := by
  cases q with
  | zero =>
    have a : prev J 0 = 0 := J.cocomplex.shape 0 0 (by simp)
    rw [a]
    change z = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨0,by rw [map_zero,map_zero]⟩
    · rintro ⟨y,h⟩
      apply Cech.inj (inc_mono J 0) V
      rw [map_zero]
      exact h.symm
  | succ q =>
    change (∃ y, action (proj J q) V y = z) ↔
      ∃ y, action (Resolution.d J q) V y = action (inc J (q+1)) V z
    rw [← proj_inc]
    exact exists_congr fun _ => (Cech.inj (inc_mono J (q+1)) V).eq_iff.symm

theorem extend_cycle (h : Carries M V P) (i : P ≤ V)
    (x : Sec (term J q) P) (hx : action (Resolution.d J q) P x = 0) :
    ∃ y : Sec (term J q) V, action (Resolution.d J q) V y = 0 ∧
      rst (term J q) i y = x := by
  obtain ⟨z,rfl⟩ := inc_of_cycle J q x hx
  obtain ⟨t,rfl⟩ := h.extend J i z
  exact ⟨action (inc J q) V t,action_null (inc_d J q) t,(action_res _ _ _).symm⟩

theorem detect_cycle (h : Carries M V P) (i : P ≤ V)
    (x : Sec (term J q) V) (hx : action (Resolution.d J q) V x = 0)
    (y : Sec (term J (q-1)) P) (hy : action (prev J q) P y = rst (term J q) i x) :
    ∃ t, action (prev J q) V t = x := by
  obtain ⟨z,rfl⟩ := inc_of_cycle J q x hx
  apply (boundary_iff J q z).mp
  apply h.boundary J i
  apply (boundary_iff J q _).mpr
  exact ⟨y,hy.trans (action_res _ _ _).symm⟩
end Oka.Grauert.OpenExcision
