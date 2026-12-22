import ANNSUedaBridge.AsymptoticPicard

/-! ANNS IV.6.14. A single line bundle witnesses the failure of the formal
principle when the normal class is non-torsion and its rate is zero. -/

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
  (g : Good P.U)

open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet

#check LinearModel.asymptotically_zero
#check ANNS.ChapterIII.FiberExpansion.Line.represents

-- The transition cocycle is obtained from the unitary presentation.
include h l g in
example (hn : ¬ IsOfFinAddOrder (line P)) (he : alpha P h = 0) :
    let _ := charted P b
    let _ := manifold P b
    ¬ ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ∧
      ∃ F : AnalyticPicard.Atlas (center V),
        ¬ F.line.TrivialNear (center V) ∧ F.line.formalClass F.covers = 1 ∧
          ∀ n, F.line.JetTrivial (center V) n := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨_, p⟩ := ANNS.ChapterIII.FiberExpansion.Line.represents h
  obtain ⟨_, F, _, ht, hf, hj⟩ :=
    LinearModel.asymptotically_zero P b h l g p hn he
  exact ⟨fun hF => ht (hF F.line F.covers hf), F, ht, hf, hj⟩

end
