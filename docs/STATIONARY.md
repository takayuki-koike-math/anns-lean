# III.2.72 · Constructing a resolution from finite stages

[日本語](STATIONARY.ja.md) · [ANNS, p. 442](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=460) · [Chapter III](CHAPTER_III.md) · [Examples](../Examples/ResolutionStages.lean)

This criterion constructs a resolution from a given sequence of modifications. The [counterexample to a globally ordered tower](RESOLUTION.md) shows that this criterion cannot apply to every reduced complex space. For compact singular loci, use the [finite resolution theorem](../Examples/SamuelCompactResolution.lean) directly.

```lean
import ANNS.ChapterIII.StableStrategy

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

#check resolved_of_strategy
#check resolved_iff_settles
#check resolved_iff_escape
#check Stages.Escapes.stabilizes
#check Stages.Stabilizes.tower
#check simple_of_compact_windows
```

## Applying the criterion

1. Give [Stages](../ANNS/ChapterIII/StableStages.lean) for the singular set of the base. This specifies one sequence of blowups with smooth closed centers over the singular set and compatible projections to the base. Isomorphisms may be inserted at any point.
2. Prove [SettlesOn](../ANNS/ChapterIII/StableStep.lean) for each compact subset of the singular set. Choose an open neighborhood and a finite stage at which the inverse image of the singular set has simple normal crossings over that neighborhood. Each subsequent modification must be supported away from that neighborhood. Different compact sets can use different neighborhoods and stages of the same sequence.
3. Apply the reverse implication of [resolved_iff_settles](../ANNS/ChapterIII/StablePersist.lean). The result is [Parallel.Resolved](../ANNS/ChapterIII/ParallelResolve.lean), including a proper surjection, a biholomorphism over the regular locus, a simple normal crossings inverse image and only finitely many nontrivial steps over each relatively compact open subset.

## Why the limit exists

[StableImages](../ANNS/ChapterIII/StableImages.lean) uses the proper mapping theorem and a locally finite union of images to find a common exceptional set for later transitions. [StableWindow](../ANNS/ChapterIII/StableWindow.lean) and [LimitGluingLift](../ANNS/ChapterIII/LimitGluingLift.lean) identify open subspaces of finite stages on overlaps. Reducedness and agreement over the dense regular part give uniqueness. [StableTower](../ANNS/ChapterIII/StableTower.lean) constructs the projections from the resulting locally ringed space to all finite stages.

Two local branches through a point may belong to one global irreducible component. [SimpleCompactWindows](../ANNS/ChapterIII/SimpleCompactWindows.lean) uses a compact set that detects these branches together to transfer simplicity to the limit.

## Extending finite sequences

The third [example](../Examples/ResolutionStages.lean) uses [Schedule.Strategy](../ANNS/ChapterIII/StableStrategy.lean). Fix a compact exhaustion, a collection of allowed states at each step and a starting state. From every allowed state, give a finite sequence of blowups with centers away from the previous compact set. The new state must be allowed and the total transform must be simple near the next compact set.

`resolved_of_strategy` concatenates these finite sequences and constructs the resolution.
