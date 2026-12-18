module

public import ANNS.ChapterIII.PolarDensity
public import ANNS.ChapterIII.AnalyticZeroSet

/-! # ANNS III.2.93. Local logarithms of holomorphic equations and propagation of the interior. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

theorem analytic_potential (he : A.AnalyticSubset E) (x : X) :
    ∃ (W : Set X) (p : X → WithBot ℝ),IsOpen W ∧ IsConnected W ∧ x ∈ W ∧
      A.PshOn p W ∧ ∀ y ∈ W, y ∈ E ↔ p y = ⊥ := by
  obtain ⟨D,hx,k,s,hs⟩ := definition_2_27.mp he x
  obtain ⟨W,ho,hc,hy,hw⟩ := A.connected_nhds (D.isOpen.mem_nhds hx)
  let F (i : Fin k) := extend (A := A) (s i)
  refine ⟨W,_,ho,hc,hy,log_sum_on F (fun i _ h ↦ extend_good _ (hw h)),fun z hz ↦ ?_⟩
  rw [Poles.pole,hs ⟨z,hw hz⟩]
  exact forall_congr' fun i ↦ iff_of_eq
    (congrArg (· = 0) (extend_eq (A := A) (s i) ⟨z,hw hz⟩).symm)

theorem analytic_interior_closed (he : A.AnalyticSubset E) :
    IsClosed (interior E) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨W,p,ho,hc,hy,hp,ht⟩ := analytic_potential he x
  by_cases h : ∃ y ∈ W, p y ≠ ⊥
  · obtain ⟨y,hi,hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
      (ho.eventually_mem hy)).exists
    obtain ⟨z,⟨hz,hi'⟩,hne⟩ := finite_window hp ho
      (nontrivial_of_connected hc.isPreconnected h) hy'
      (inter_mem (ho.mem_nhds hy') (isOpen_interior.mem_nhds hi))
    exact (hne ((ht z hz).mp (interior_subset hi'))).elim
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hy)
    (fun z hz ↦ (ht z hz).mpr (by_contra fun hz' ↦ h ⟨z,hz,hz'⟩)))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
