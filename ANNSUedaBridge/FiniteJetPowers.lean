module

public import ANNS.ChapterIII.StalkConditions
public import ANNS.ChapterIII.StalkInclusions
public import ANNSUedaBridge.AdicGermEntry

/-! # ANNS IV.2.21–22. Realizing powers on stalks without a finite generation hypothesis -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage


variable {B A : Opens R.space}

def powerIdeal (J : DefiningIdeal R) (n : ℕ) := conditions (fun p => J.atPoint p ^ n)

theorem power_at (J : DefiningIdeal R) (n : ℕ) (x : R.space) :
    (powerIdeal J n).atPoint x = J.atPoint x ^ n := by
  apply le_antisymm (condition_le (fun p => J.atPoint p ^ n) x)
  induction n with
  | zero =>
    intro a _
    obtain ⟨B,h,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
    apply (powerIdeal J 0).germ_mem h
    intro y hy
    change germAt R hy s ∈ J.atPoint y ^ 0
    rw [pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨A,u,s,hs,rfl⟩ := ((powerIdeal J n).mem_atPoint _).mp (ih ha)
    obtain ⟨B,v,t,ht,rfl⟩ := (J.mem_atPoint _).mp hb
    let i : A ⊓ B ≤ A := inf_le_left
    let j : A ⊓ B ≤ B := inf_le_right
    let r : Ringed.Sections R.space (A ⊓ B) := R.space.presheaf.map (homOfLE i).op s *
      R.space.presheaf.map (homOfLE j).op t
    have e (y) (h : y ∈ A ⊓ B) :
        germAt R h r = germAt R (i h) s * germAt R (j h) t := by
      unfold r
      rw [map_mul,germAt_res,germAt_res]
    apply ((powerIdeal J (n+1)).mem_atPoint _).mpr
    refine ⟨A ⊓ B,⟨u,v⟩,r,?_,e x ⟨u,v⟩⟩
    intro y h
    change germAt R h r ∈ J.atPoint y ^ (n+1)
    rw [e,pow_succ]
    exact Ideal.mul_mem_mul (hs y (i h)) (J.germ_mem (j h) ht)

theorem nearby_power (hx : x ∈ B) (s : Ringed.Sections R.space B)
    (h : germAt R hx s ∈ J.atPoint x ^ n) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ B, germAt R hy s ∈ J.atPoint y ^ n := by
  rw [← power_at] at h
  filter_upwards [StalkComparison.nearby (powerIdeal J n) hx h] with y hy
  intro b
  exact (power_at J n y).le (hy b)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
