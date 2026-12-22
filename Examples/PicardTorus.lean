import ANNS.ChapterIII.PicardTorus

noncomputable section

open CategoryTheory ANNS.ChapterII ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.AnalyticGeometry HolBundle HolBundle.Presentation
open Picard Picard.Torus
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext complexOnO realOnO towerOnO

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] {A : Atlas X} {n : ℕ} {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)

include g hg

example : IsTorus (periodGroup A.object) (formula_194 (example_2_31_i A.manifold))
    (Hodge.DeRham.number A 0 1) :=
  (proposition_2_138 g hg _).1

example : ∃ β : Module.Basis (Fin (2 * Hodge.DeRham.number A 0 1)) ℝ (Hs (O A.object) 1),
    Submodule.span ℤ (Set.range β) = (periodGroup A.object).toIntSubmodule :=
  actual_basis g hg

example (L : HolBundle.Object A 1) (h : HolBundle.Presentation.c1 (X:=TopCat.of X) L.data = 0) :
    Potentials.FlatLines.HasFlatStructure L :=
  unitary_bundle g hg (example_2_31_i A.manifold) L h
