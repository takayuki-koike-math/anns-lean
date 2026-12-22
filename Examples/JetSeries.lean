import ANNSUedaBridge.FormalTrichotomy

/-! ANNS IV.3.4. What can restrictions to all finite jets detect?
The three examples compare FPLB and injectivity, lift each finite truncation
of the factorial series, and exhibit an analytic class invisible at every order. -/

open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer
open ANNS.ChapterIV.JetTopology ANNS.ChapterIV.JetTopology.JetSystem
open ANNS.ChapterIV.JetTopology.LinearTube
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel
open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6400

attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

variable {X : TopCat.{0}} {B : ANNS.ChapterIII.ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
  (P : HolBundle.Presentation B V 1) (b : B.Pure 1)
  [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
  [Finite P.I] (h : P.IsUnitaryFlat) (l : PlaneCover P)
  (k : Elliptic.CanonicalZero b) (g : Good P.U)

#check LinearModel.example_3_4
#check LinearModel.example_3_4_injective
#check LinearModel.example_3_4_embedding
#check LinearModel.example_3_4_torsion
#check LinearModel.formula_288_range

-- IV.6.14 and IV.3.4. In this model the formal principle for line bundles
-- is equivalent to injectivity of the comparison on first cohomology.
include k g in
example :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      Function.Injective (formalMap P b h l) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  have f := corollary_6_14 P b h l k g
  have i := example_3_4_injective P b h l k g
  constructor
  · intro hf
    rcases f.mp hf with o | ⟨_,hp⟩
    · exact i.mpr (Or.inl o)
    exact i.mpr (Or.inr hp)
  intro hi
  by_cases o : IsOfFinAddOrder (line P)
  · exact f.mpr (Or.inl o)
  exact f.mpr (Or.inr ⟨o,(i.mp hi).resolve_left o⟩)

-- (288). The factorial series has no analytic lift. For each finite order μ
-- we can nevertheless find a lift y that agrees with it through that jet.
include k g in
example {m : ℕ} (hm : 0 < m) (ord : addOrderOf (line P) = m) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    ∃ (e : (completed (center V)).HOne ≃L[ℂ] (ℕ → ℂ))
      (j : ∀ μ, (jets (center V) μ).HOne ≃ₗ[ℂ] PowerGerm.Block m μ),
      let x := e.symm PowerGerm.factorial
      x ∉ Set.range (formalMap P b h l) ∧
        ∀ μ, j μ (JetSystem.coefficient (center V) μ x) =
          PowerGerm.trim m μ PowerGerm.factorial ∧
        ∃ y : Germ P, JetSystem.coefficient (center V) μ (formalMap P b h l y) =
          JetSystem.coefficient (center V) μ x := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨_,e,j,_,_,hj,_,_,hF,_⟩ := example_3_4_torsion P b h l k g hm ord
  refine ⟨e,j,hF,?_⟩
  intro μ
  have ht := hj (e.symm PowerGerm.factorial) μ
  rw [e.apply_symm_apply] at ht
  obtain ⟨y,hy⟩ := truncate_surjective P b h l μ
    (JetSystem.coefficient (center V) μ (e.symm PowerGerm.factorial))
  exact ⟨ht.symm,y,(formalMap_jet P b h l μ y).trans hy⟩

-- (245). At infinite order and zero rate one fixed nonzero analytic class
-- restricts to zero on the completion and on every finite thickening.
include g in
example (hn : ¬ IsOfFinAddOrder (line P)) (hz : alpha P h = 0) :
    let _ := charted P b
    let _ := manifold P b
    ∃ y : Germ P, y ≠ 0 ∧ formalMap P b h l y = 0 ∧
      ∀ μ, truncate P b h l μ y = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨_,p⟩ := ANNS.ChapterIII.FiberExpansion.Line.represents h
  obtain ⟨t,hnz,hf,hj,_⟩ := formula_245 P b h l p g hn hz
  exact ⟨class245 P h p t,hnz,hf,hj⟩

end
