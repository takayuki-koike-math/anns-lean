import ANNS.ChapterII.FlatChernPower

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open ANNS.AlgebraicTopology CousinData ContinuousAtlas

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    (hX : LocallyContractibleSpace X)
    [Module.Finite ℤ (IntegralSingularHomology X 1)]

include hX in
-- No connectedness hypothesis is required.
example (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      ∃ n : ℕ, 0 < n ∧ (powerBundle P n).atlas.Isomorphic (Transition.productAtlas X) :=
  flat_iff_power hX P

include hX in
-- Both directions of the criterion in Mini-Exercise II.3.88(ii).
example :
    (∀ F : CousinData.Flat.Presented X ℂˣ ℂ,
      F.space.atlas.Isomorphic (Transition.productAtlas X)) ↔
        Module.IsTorsionFree ℤ (IntegralSingularHomology X 1) :=
  mini_exercise_3_88_ii_iff hX
