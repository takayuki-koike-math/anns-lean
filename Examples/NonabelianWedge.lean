module

import ANNS.ChapterI.WedgeMonodromy

/-! Mini-Exercise I.7.1(iv). A pair of noncommuting loop classes. -/

noncomputable section
open ANNS

open ANNS.AlgebraicTopology TwoCircles
example : LocallyPathConnectedSpace Wedge ∧ PathConnectedSpace Wedge ∧
    ∃ a b : Pi1 Wedge origin, a * b ≠ b * a := mini_7_1_iv
example : loopClass first * loopClass second ≠ loopClass second * loopClass first := generators
