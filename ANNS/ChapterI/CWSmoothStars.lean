module

public import ANNS.ChapterI.CWGoodCover
public import ANNS.ChapterI.NativeOpenParallelCohomology

/-! # I.7.25 — open stars as smooth domains for the flat Poincaré lemma
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

variable [T2Space X]

open TopologicalSpace NativeOpenFlat BundleConnection
open scoped ContDiff Manifold

def meetingOpen (s : Finset (Nodes X)) : Opens X :=
  ⟨⋂ v ∈ s,T.U v,isOpen_biInter_finset fun v _ ↦ T.isOpen_U v⟩

theorem meeting_contractible (s : Finset (Nodes X)) (hs : s.Nonempty)
    (h : (T.meetingOpen s : Set X).Nonempty) : ContractibleSpace (T.meetingOpen s) :=
  T.contractible s hs h

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι X G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (s : Finset (Nodes X)) (hs : s.Nonempty) (h : (T.meetingOpen s : Set X).Nonempty)

include h hs

def meetingZero (hs : s.Nonempty) (h : (T.meetingOpen s : Set X).Nonempty) :
    Cohomology c hc A (T.meetingOpen s) 0 ≃ₗ[ℂ] (Fin r → ℂ) := by
  let := T.meeting_contractible s hs h
  exact contractibleZeroEquiv c hc A _

theorem meeting_positive (p : ℕ) : Subsingleton (Cohomology c hc A (T.meetingOpen s) (p+1)) := by
  let := T.meeting_contractible s hs h
  exact contractible_positive c hc A _ p

theorem meeting_primitive (p : ℕ) (α : Primal.Open.Space A (T.meetingOpen s) (p+1))
    (hα : NativeOpenFlat.d c hc A (T.meetingOpen s) (p+1) α = 0) :
    ∃ β : Primal.Open.Space A (T.meetingOpen s) p,
      NativeOpenFlat.d c hc A (T.meetingOpen s) p β = α := by
  let := T.meeting_contractible s hs h
  exact contractible_primitive c hc A _ p _ hα

end ANNS.SimplicialStars.Cells.Structure
