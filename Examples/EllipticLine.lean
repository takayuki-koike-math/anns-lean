import ANNSUedaBridge.EllipticPrinciple

/-! ANNS IV.6.14. Detect torsion from the formal principle and first cohomology
along the zero section of a unitary flat line bundle on an elliptic curve. -/

open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open ANNS.ChapterIV.JetTopology ANNS.ChapterIV.JetTopology.LinearTube
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

variable {X : TopCat.{0}} {B : ANNS.ChapterIII.ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
  (P : HolBundle.Presentation B V 1) (b : B.Pure 1)
  [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
  [Finite P.I] (h : P.IsUnitaryFlat) (l : PlaneCover P)
  (k : Elliptic.CanonicalZero b) (g : Good P.U)

open AnalyticGerm Logarithmic

#check LinearModel.corollary_6_14
#check LinearModel.hausdorff
#check LinearModel.cohomology
#check ANNS.ChapterIV.JetTopology.LinearTube.finite_criterion

include h l k g

-- The topology here is the natural topology on cohomology of germs.
example :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      @T2Space (convergent (center V)).HOne (Families.natural (center V)) := by
  let _ := charted P b
  let _ := manifold P b
  exact Iff.trans (LinearModel.corollary_6_14 P b h l k g)
    (Iff.symm (LinearModel.hausdorff P b h l k g))

-- Among models satisfying FPLB, infinite-dimensional H¹ detects torsion.
example :
    let _ := charted P b
    let _ := manifold P b
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ∧
      ¬ FiniteDimensional ℂ (convergent (center V)).HOne ↔
      IsOfFinAddOrder (line P) := by
  let _ := charted P b
  let _ := manifold P b
  have fplb := LinearModel.corollary_6_14 P b h l k g
  have finiteH := finite_criterion P h l (compatible P b) (reduced P b) k g
  constructor
  · rintro ⟨hf, hi⟩
    exact Or.resolve_right (Iff.mp fplb hf) (fun a => hi (finiteH.mpr a))
  · intro ht
    have hx : ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) :=
      @Iff.mpr (ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V)) _ fplb (Or.inl ht)
    exact And.intro hx (fun hd => (finiteH.mp hd).1 ht)

end
