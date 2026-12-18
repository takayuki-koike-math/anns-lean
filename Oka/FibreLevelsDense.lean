module

public import Oka.FibreLevelsVariation

/-! The exceptional set has empty relative interior, by minimizing total dimension on any relatively open piece. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}
variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

include e t

theorem rise {p : Y} (hp : p ∈ varying h E) :
    ∃ v, p ∈ closure (E ∩ piece h v) ∧ v < h p ∧
      weighted (fun _ => 1) v < weighted (fun _ => 1) (h p) := by
  have r := (changes hp.1).mp hp
  rw [decompose e t] at r
  obtain ⟨v,w⟩ := mem_iUnion.mp r
  have l : v.val ≤ h p := by
    by_contra k
    exact mem_closure_iff_frequently.mp w ((t p).mono fun y hy he =>
      k (le_trans (show v.val = h y from Eq.symm he.2).le hy))
  have n : v.val ≠ h p := v.property
  have z := (e p).choose_spec
  exact ⟨v.val,w,lt_of_le_of_ne l n,lt_of_le_of_ne (weighted_le _ z l)
    (fun hv => n (funext fun i => (weighted_eq_iff _ z l).mp hv i Nat.one_pos))⟩

theorem dense (a : IsClosed E) : closure (E \ varying h E) = E := by
  refine Subset.antisymm (closure_minimal sdiff_subset a) ?_
  intro p hp
  rw [mem_closure_iff]
  intro U o hu
  let c := fun _ : ℕ => 1
  let T := (fun y => weighted c (h y)) '' (U ∩ E)
  have r : T.Nonempty := (show (U ∩ E).Nonempty from ⟨p,hu,hp⟩).image _
  obtain ⟨x,hx,k⟩ := Nat.sInf_mem r
  refine ⟨x,hx.1,hx.2,fun v => ?_⟩
  obtain ⟨w,l,_,s⟩ := rise e t v
  obtain ⟨y,hy,he,z⟩ := (mem_closure_iff.mp l) U o hx.1
  have i : weighted c w ∈ T := ⟨y,⟨hy,he⟩,congrArg (weighted c) z⟩
  exact s.not_ge ((show weighted c (h x) = sInf T from k).le.trans (Nat.sInf_le i))
end Oka.Grauert.FibreLevels
