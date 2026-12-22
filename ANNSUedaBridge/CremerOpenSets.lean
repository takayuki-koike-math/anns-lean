module

public import ANNSUedaBridge.BrjunoDisc
public import ANNSUedaBridge.SmallCyclesUniversal
public import ANNS.ChapterI.DiophantineMeasure

/-! # ANNS III.3.15. The open sets in the proof of Proposition III.3.15. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CremerMeasure
open MeasureTheory ANNS.ChapterIII.SmallCycles
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ A B C τ α : ℝ} {d n k N j : ℕ} {a : Angles} {μ : ℂ}
/-- The indices in the book are positive. This version uses the tail
n > N and the tolerance 1/(j+1), starting with N=j=0. -/
def level (d : ℕ) (A : ℝ) (N j : ℕ) :=
  {a : Angles | ∃ n : ℕ, N < n ∧ A^n * bound d (rot a) n < 1/((j:ℝ)+1)}

theorem level_open (d : ℕ) (A : ℝ) (N j : ℕ) : IsOpen (level d A N j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨n,p,w⟩
  have t : Continuous (fun b => A^n * bound d (rot b) n) :=
    continuous_const.mul (continuous_bound d n)
  filter_upwards [t.continuousAt.eventually (gt_mem_nhds w)] with b h
  exact ⟨n,p,h⟩

theorem level_dense (p : 2 ≤ d) (A : ℝ) (N j : ℕ) : Dense (level d A N j) :=
  dense_of_mem_residual (one_step p A N (ε:=1/((j:ℝ)+1)) (by positivity))

theorem cremer_levels (d : ℕ) (A : ℝ) :
    {a : Angles | Cremer d A (rot a)} = ⋂ N : ℕ, ⋂ j : ℕ, level d A N j := by
  ext a
  rw [mem_ofPred_eq,cremer_iff]
  simp only [mem_iInter,level,mem_ofPred_eq]
  constructor
  · intro h N j
    obtain ⟨n,hn,t⟩ := frequently_atTop.mp (h (1/((j:ℝ)+1)) (by positivity)) (N+1)
    exact ⟨n,hn,t⟩
  intro h ε e
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j,k⟩ := exists_nat_one_div_lt e
  obtain ⟨n,p,b⟩ := h N j
  exact ⟨n,p.le,b.trans k⟩
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
