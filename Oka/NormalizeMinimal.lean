module

public import Oka.NormalizeSelector
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Identification of the minimal primes of the base stalk with the ideals of its branches. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

variable [T2Space X] (a : Atlas A)
include a

theorem contains_branch (P : Ideal (baseStalk A p)) (h : P.IsPrime) :
    ∃ w : Points A p, branchIdeal w ≤ P := by
  let _ := ((finite_over a).finite p).fintype
  by_contra e
  have ex (w : Points A p) : ∃ r ∈ branchIdeal w, r ∉ P := by
    by_contra! k
    exact e ⟨w,fun _ hr => k _ hr⟩
  choose r hr k using ex
  have hn : (∏ w : Points A p, r w) = 0 := by
    apply branch_detects a
    intro w
    rw [map_prod,map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (hr w)
  have hp : (∏ w : Points A p, r w) ∈ P := hn.symm ▸ P.zero_mem
  obtain ⟨w,_,hw⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  exact k w hw

variable [LocallyCompactSpace X]

theorem branch_minimal (w : Points A p) :
    branchIdeal w ∈ minimalPrimes (baseStalk A p) := by
  refine ⟨⟨branchIdeal_prime a w,bot_le⟩,?_⟩
  intro P hP i
  obtain ⟨y,hy⟩ := contains_branch a P hP.1
  rwa [← (branchIdeal_le a).mp (hy.trans i)]

theorem minimal_branch {P : Ideal (baseStalk A p)} (h : P ∈ minimalPrimes (baseStalk A p)) :
    ∃ w : Points A p, branchIdeal w = P := by
  obtain ⟨w,hw⟩ := contains_branch a P h.1.1
  exact ⟨w,le_antisymm hw (h.2 ⟨branchIdeal_prime a w,bot_le⟩ hw)⟩
end Oka.Grauert.Normalize
