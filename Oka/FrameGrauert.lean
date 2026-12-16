module

public import Oka.CutGuard
public import Oka.StructureGrauert

/-! For coherent sheaves on a manifold, the estimates follow from the existence of Fréchet topologies on section spaces. The finite resolutions are chosen separately near each point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)


variable (sm : Smooth A) (T : Cut.Topologies A M) {d : ℕ}



namespace Cut

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a hf hM sm T in
theorem input_of_topologies (dim : EmbeddingDimensionLE A d) {bs : Smooth B}
    (R : Base bs) (p : Y) : ∃ C : PairCover A f p, Input bs C g M := by
  obtain ⟨C,e⟩ := framed_cover a hM hf p
  refine ⟨C,local_input (S := T.induced bs g) R C ?_ ?_⟩
  · rintro U L ⟨i,m⟩ k H H' hc hi
    let F := (e i).some
    exact compact_span sm T hM F.gen H H' (F.z m) k hc hi
  · rintro U L ⟨i,m⟩ k H H' s h
    exact (e i).some.division sm T a.coherent hM dim H H' m h

end Cut

include sm a hf hM T in
theorem proper_charts (b : Atlas B) {bs : Smooth B} (R : Cut.Base bs)
    (c : Cut.LocalCuts B) (dim : EmbeddingDimensionLE A d) (q : ℕ) :
    Coherent B.R (imageModule g q M) :=
  Cut.of_graph g b c hM (Cut.input_of_topologies g a hf hM sm T dim R) q

end Oka.Grauert
