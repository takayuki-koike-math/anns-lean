module

public import ANNS.ChapterIII.AnalyticGermTest

/-! # ANNS III.2.45. Closed representatives and closedness of an analytic set near its centre -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

theorem representative (P : SetGerm R x) : ∃ A, setGerm R x A = P :=
  Filter.Germ.inductionOn P fun a ↦ ⟨{y | a y},rfl⟩

theorem Analytic.point (ha : Analytic R x (setGerm R x A)) (hn : setGerm R x A ≠ ⊥) :
    x ∈ A := by
  have hx : x ∈ (vanishing R A).support := mt (proper_iff (setGerm R x A)).mp hn
  obtain ⟨U,hx',n,s,he⟩ := equations_iff.mp ha
  exact (he ⟨x,hx'⟩).mpr fun i ↦ (vanishing R A).mem_support_iff.mp hx U hx' (s i)
    ((vanishing_iff _).mpr fun y hy ↦ (he y).mp hy i)

theorem Analytic.avoids (ha : Analytic R x (setGerm R x A)) (hn : x ∉ A) :
    ∀ᶠ y in 𝓝 x, y ∉ A := by
  have he : setGerm R x A = setGerm R x ∅ := not_not.mp (mt ha.point hn)
  exact (setGerm_eq.mp he).mono fun _ h ↦ h.mp

theorem Analytic.closure (ha : Analytic R x (setGerm R x A)) :
    setGerm R x (_root_.closure A) = setGerm R x A := by
  apply setGerm_eq.mpr
  filter_upwards [ha.near] with y hy
  exact ⟨fun he ↦ by_contra fun hn ↦ (mem_closure_iff_frequently.mp he) (hy.avoids hn),
    fun he ↦ subset_closure he⟩

theorem Analytic.closed_representative (ha : Analytic R x P) :
    ∃ A, IsClosed A ∧ setGerm R x A = P := by
  obtain ⟨A,rfl⟩ := representative P
  exact ⟨_root_.closure A,isClosed_closure,ha.closure⟩

theorem closure_le (he : setGerm R x A ≤ setGerm R x B) :
    setGerm R x (closure A) ≤ setGerm R x (closure B) := by
  apply set_le.mpr
  filter_upwards [(set_le.mp he).eventually_nhds] with y hy h
  exact mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp h).and_eventually hy).mono
    fun _ he ↦ he.2 he.1)

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
