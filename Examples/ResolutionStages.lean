import ANNS.ChapterIII.StableStrategy

open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

open Reduction

-- A single sequence of stages is used for all compact subsets.
-- The index and the open neighborhood may depend on the compact set.
example {R : LocRingSpC} (b : Stages R (singular R))
    (h : ∀ K : Set R.space, K ⊆ singular R → IsCompact K → b.SettlesOn K) :
    Parallel.Resolved R :=
  resolved_iff_settles.mpr ⟨b,h⟩

-- The sequence can also be checked via its individual exceptional sets
-- and simple total transforms at cofinally many finite stages.
example {R : LocRingSpC} (b : Stages R (singular R))
    (e : b.Escapes) (f : b.Finishes) : Parallel.Resolved R :=
  resolved_iff_escape.mpr ⟨b,e,f⟩

-- Supply the finite extension procedure instead of an infinite sequence.
example {R : LocRingSpC} (h : IsComplexSpace R) (hr : Reduced R)
    (p : Schedule.Strategy R (singular R)) : Parallel.Resolved R :=
  resolved_of_strategy h hr p
