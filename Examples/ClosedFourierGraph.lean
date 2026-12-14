module

import ANNS.ChapterI.FourierComplement

/-! I.6.7. An explicit closed noncomplemented subspace. -/

noncomputable section
open ANNS

open Uncomplemented
example : CompleteSpace Ambient := inferInstance
example : IsClosed (graphs : Set Ambient) := graphs_closed
example (B : Submodule ℂ Ambient) : ¬ graphs.IsTopCompl B := no_topological_complement B
example : ∃ A : Submodule ℂ Ambient, IsClosed (A : Set Ambient) ∧ ∀ B, ¬ A.IsTopCompl B :=
  closed_uncomplemented
