module

public import ANNSUedaBridge.FormalPowerStalk

/-! # ANNS IV.6.1–4 and IV.6.15. Cofinality over a compact center using III.2.37 -/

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
variable {R : LocRingSpC} {J D : DefiningIdeal R} {U : Opens R.space}
  {x : R.space} {m n : ℕ}

/-- IV.2.23, the uniform ideal containment. The ambient complex space
may be noncompact and nonreduced. -/
theorem uniform (p : IsComplexSpace R) (hj : LocallyFinitelyGenerated J.asModule)
    (hd : LocallyFinitelyGenerated D.asModule) (d : D.support ⊆ J.support)
    (c : IsCompact D.support) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : R.space,(J.atPoint x)^n ≤ D.atPoint x := by
  let U := fun n : ℕ => interior {x : R.space | (J.atPoint x)^n ≤ D.atPoint x}
  have mono : Monotone U := by
    intro m n hmn
    exact interior_mono fun _ hy => (Ideal.pow_le_pow_right hmn).trans hy
  have v : D.support ⊆ ⋃ n,U n := fun x _ =>
    let ⟨k,h⟩ := at_point p hj hd d x
    mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr h⟩
  obtain ⟨n,hn⟩ := c.elim_directed_cover U (fun _ => isOpen_interior) v mono.directed_le
  refine ⟨n+1,Nat.succ_pos _,fun x => ?_⟩
  by_cases h : x ∈ D.support
  · exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans (interior_subset (hn h))
  have hv : D.atPoint x = ⊤ := not_not.mp (D.mem_support.not.mp h)
  rw [hv]
  exact le_top

theorem uniform_powers (q : ∀ x : R.space,(J.atPoint x)^m ≤ D.atPoint x)
    (n : ℕ) (x : R.space) :
    (J.atPoint x)^(m*(n+1)+1) ≤ (D.atPoint x)^(n+1) := by
  apply (Ideal.pow_le_pow_right (Nat.le_succ _)).trans
  rw [pow_mul]
  exact pow_le_pow_left' (q x) (n+1)

end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
