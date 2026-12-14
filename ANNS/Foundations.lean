module

public import Mathlib

/-!
# ANNS foundations

The reference is Takayuki Koike, ANNS, version 1.2 (2026-11-04).
Numbered results will be exported from `ANNS.ChapterI`, `ANNS.ChapterII`,
and `ANNS.ChapterIII`. Mathematical assumptions are explicit arguments.
-/

@[expose] public section

namespace ANNS

/-- ANNS uses “connected” to include nonemptiness. -/
abbrev ConnectedSubset {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  IsConnected s

end ANNS
