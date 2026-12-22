module

public import ANNSUedaBridge.DynamicsNormalForm
public import ANNS.ChapterII.Siegel.SiegelMajorantTheorem

/-! # ANNS III.3.10. The compositions in (252) and the partitions of II.1.1 -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


/-- The sum in (252). Single-block terms are accounted for separately. -/
def nonlinear (a b : ℕ → ℂ) (n : ℕ) :=
  ∑ xs ∈ coefficientPartitions n, a xs.length * complexVertexProduct b xs

theorem blocks_bij (hn : 0 < n) (F : List ℕ → ℂ) :
    ∑ l ∈ Finset.univ.erase (Composition.single n hn), F l.blocks =
      ∑ xs ∈ coefficientPartitions n, F xs := by
  refine Finset.sum_bij (fun c _ => c.blocks) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    have h : l.length ≠ 1 := by
      simpa [Composition.eq_single_iff_length] using (Finset.mem_erase.mp hl).1
    have hp := l.length_pos_of_pos hn
    exact (coefficient_mem_partitions _ _).mpr
      ⟨by rw [l.blocks_length]; omega,l.blocks_sum,fun _ u => l.blocks_pos u⟩
  · exact fun _ _ _ _ e => Composition.ext e
  intro xs hx
  obtain ⟨p,u,v⟩ := (coefficient_mem_partitions _ _).mp hx
  let l : Composition n := ⟨xs,fun {i} h => v i h,u⟩
  refine ⟨l,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
  intro h
  have t : l.length = 1 := by rw [h,Composition.single_length]
  change xs.length = 1 at t
  omega

theorem product (b : ℕ → ℂ) (l : Composition n) :
    (∏ i, b (l.blocksFun i)) = complexVertexProduct b l.blocks := by
  have h : ∀ xs : List ℕ, (xs.map b).prod = complexVertexProduct b xs := by
    intro xs
    induction xs with
    | nil => simp [complexVertexProduct]
    | cons i xs ih => simp [complexVertexProduct,ih]
  rw [← h,← List.prod_ofFn]
  exact congrArg List.prod (by rw [← l.ofFn_blocksFun,List.map_ofFn]; rfl)

end Schroeder

end
end ANNS.ChapterIII.Dynamics
