module

public import ANNS.ChapterIII.HodgeReductionStep

/-! # ANNS III.2.126. Finite descent through the filtration gives the harmonic representative in every degree -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]

theorem step_harmonic (hg : g.Kahler) (m : ℕ) (bound : k < l+m)
    {v : P.MixedForm ⊤} (hv : v ∈ step P k l) (hc : u.metric.connection.D ⊤ v = 0) :
    v ∈ totalHarmonic g u.metric k ⊔ boundaries u k := by
  induction m generalizing l v with
  | zero =>
    rw [step_end (by omega),Submodule.mem_bot] at hv
    rw [hv]
    exact Submodule.zero_mem _
  | succ m ih =>
    by_cases h : k < l
    · rw [step_end h,Submodule.mem_bot] at hv
      rw [hv]
      exact Submodule.zero_mem _
    obtain ⟨z,d,w,hz,hd,hw,hw',e⟩ := reduce_step g u hg (le_of_not_gt h) hv hc
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup.mpr ⟨z,hz,d,hd,rfl⟩)
      (ih (l := l+1) (by omega) hw hw')

theorem hodge_cycles (hg : g.Kahler) (k : ℕ) :
    cycles u k = totalHarmonic g u.metric k ⊔ boundaries u k := by
  apply le_antisymm _ (sup_le (harmonic_closed g u) (boundaries_closed u))
  intro v hv
  exact step_harmonic g u hg (l := 0) (k+1) (by omega) (by rw [step_zero]; exact hv.1) hv.2

theorem harmonic_disjoint (hg : g.Kahler) (k : ℕ) :
    Disjoint (totalHarmonic g u.metric k) (boundaries u k) := by
  apply Submodule.disjoint_def.mpr
  intro v hv he
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact l2_definite g u.metric (compact_global v)
    (perpendicular_of_exact g u hg (.inl (d_exact u he)) v ((total_zero_iff g u hg v).mp hv.2))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
