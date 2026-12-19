import ANNS.ChapterIII.UnitaryHodgeTheory

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation Hodge

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Atlas X} {n r : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (E : Object A r) (u : E.data.IsUnitaryFlat) (p q k : ℕ)

include hg k p q in
example : totalLaplace g u.metric ⊤ = (2 : ℂ) • box g u.metric ⊤ :=
  (proposition_2_124 g u hg k p q).1

example : totalHarmonic g u.metric k ≃ₗ[ℂ] HarmonicPieces g u.metric k :=
  (harmonicSum g u hg k).symm

example : harmonic g u.metric p q ≃ₗ⋆[ℂ] harmonic g u.dual.metric q p :=
  conjugateDual g u hg p q

example : harmonic g (IsUnitaryFlat.trivial A 1).metric p q ≃ₗ⋆[ℂ]
    harmonic g (IsUnitaryFlat.trivial A 1).metric q p :=
  conjugateScalar g hg p q
