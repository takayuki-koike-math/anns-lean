module

public import Oka.PerfectJump

/-! Lower semicontinuity of each matrix rank, and the equivalence between constancy of a cohomology dimension and constancy of both adjacent ranks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V : Opens Y} {p : Y}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem near_complement {Z : Set Y} (e : EquationsAt B Z p) (h : p ∉ Z) :
    ∀ᶠ y in 𝓝 p, y ∉ Z := by
  obtain ⟨V,hv,I,_,g,t⟩ := e
  obtain ⟨i,hi⟩ := not_forall.mp fun a => h ((t ⟨p,hv⟩).mpr a)
  have n := (B.cont (g i)).continuousAt.eventually_ne hi
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at n
  filter_upwards [n,V.isOpen.mem_nhds hv] with x hx hxV k
  exact hx ⟨x,hxV⟩ rfl ((t ⟨x,hxV⟩).mp k i)

theorem rank_lower (v : Matrix J I (Coeff B.R U)) (hp : p ∈ U) :
    ∀ᶠ y in 𝓝 p, rankAt B v p ≤ rankAt B v y :=
  (near_complement (rank_lt v hp (rankAt B v p)) (fun e => lt_irrefl (rankAt B v p) e)).mono
    fun _ h => le_of_not_gt h

variable (A : Matrix J I (Coeff B.R U)) (D : Matrix K J (Coeff B.R U))
variable (h : Y → ℕ) (hp : p ∈ U)
variable (m : ∀ x : U, h x.val + (A.map (B.ev x)).rank +
  (D.map (B.ev x)).rank = Fintype.card J)
include hp m

theorem variation :
    ∀ᶠ y in 𝓝 p, h y ≤ h p ∧ (h y = h p ↔
      rankAt B A y = rankAt B A p ∧ rankAt B D y = rankAt B D p) := by
  have l (y : Y) (hy : y ∈ U) :
      h y + rankAt B A y + rankAt B D y = Fintype.card J := by
    rw [show rankAt B A y = _ from rank_on A ⟨y,hy⟩,
      show rankAt B D y = _ from rank_on D ⟨y,hy⟩]
    exact m ⟨y,hy⟩
  have t := l p hp
  filter_upwards [U.isOpen.mem_nhds hp,rank_lower A hp,rank_lower D hp]
    with y hy a b
  have e := l y hy
  omega

theorem constant_iff :
    (∀ᶠ y in 𝓝 p, h y = h p) ↔
      (∀ᶠ y in 𝓝 p, rankAt B A y = rankAt B A p) ∧
      (∀ᶠ y in 𝓝 p, rankAt B D y = rankAt B D p) := by
  rw [← eventually_and]
  exact eventually_congr ((variation A D h hp m).mono fun _ e => e.2)
end Oka.Grauert.Perfect
