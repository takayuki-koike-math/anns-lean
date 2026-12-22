module

public import ANNSUedaBridge.RadiusCompletion

/-! # ANNS III.3.11. An exact radius point in an open set of weighted rows. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


theorem in_neighborhood (a : Available α R) (hr : 0 < r) (v : r < t) (w : t < R)
    {U : Set Data} (o : IsOpen U) (p : data r α ∈ U) :
    ∃ β, α < β ∧ Exact β t ∧ data r β ∈ U := by
  have m := data_continuous a.irrational hr v
  obtain ⟨V,hV,j⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (m (o.mem_nhds p))
  obtain ⟨δ,hδ,l⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨β,b,h,u⟩ := a.exact_right (hr.trans v) w (show α < α+δ by linarith)
  have hb : β ∈ ball α δ := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr b)]
    linarith
  exact ⟨β,b,u,j ⟨l hb,u.1⟩⟩

def lower (r t : ℝ) : Set (space r) := {d | ¬ Available d.1.1 t}

theorem lower_open (r : ℝ) (ht : 0 < t) : IsOpen (lower r t) :=
  (available_closed ht).isOpen_compl.preimage (continuous_fst.comp continuous_subtypeVal)

theorem lower_dense (hr : 0 < r) (v : r < t) : Dense (lower r t) := by
  apply dense_iff_inter_open.mpr
  intro U o hU
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨d,e⟩ := hU
  obtain ⟨_,m,α,R,g,a,rfl⟩ := mem_closure_iff.mp d.property V hV e
  obtain ⟨s,i,j⟩ := exists_between (lt_min v g)
  obtain ⟨x,_,y,z⟩ := in_neighborhood a hr i (lt_min_iff.mp j).2 hV m
  exact ⟨⟨data r x,in_space y.1 i⟩,z,y.2 t (lt_min_iff.mp j).1⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
