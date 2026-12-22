import ANNS.ChapterIII.CurveDegree

noncomputable section

open CategoryTheory
open ANNS.ChapterIII ANNS.SimplicialStars
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Picard Picard.Curve LineDegree

example (L : BundleOnLine) (m : ℤ) :
    projectiveDegree (HolBundle.Line.cl L) = m ↔
      Nonempty (L.sheaf ≅ Tautological.O (ProjectiveMetric.basis 1) m) :=
  projective_sheaf L m

example (m : ℤ) :
    projectiveDegree (HolBundle.Line.cl (twisting m)) = m :=
  degree_twist m

variable {X ι : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1) (h : IsComplexSpace A.object)
    (T : Triangulation X ι) [LinearOrder T.Vertex] (o : SurfaceDegree.Orientation T.openStar)
    (L : HolBundle.Object A 1)

include b in
example : Function.Surjective (degree T o h) := proposition_2_141 T o h b

example (g : L.data.Metric) :
    realIntegral T o L (g.realClass ⊤) = (degree T o h (HolBundle.Line.cl L) : ℝ) :=
  formula_196 T o h L g

include b in
example [SecondCountableTopology X] :
    Potentials.FlatLines.HasFlatStructure L ↔ degree T o h (HolBundle.Line.cl L) = 0 :=
  flat_iff_degree T o b h L

open scoped ContinuousMap
include b in
example [SecondCountableTopology X] [PathConnectedSpace X] {m : ℕ}
    (e : X ≃ₕ ANNS.AlgebraicTopology.Cell.Surface.Model m) (hm : 0 < m) :
    Nontrivial (Pic0 h) :=
  positive_genus (Tangent.Hermitian.choose b) h e hm
