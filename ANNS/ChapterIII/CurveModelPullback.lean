module

public import ANNS.ChapterIII.CurveReferenceFormula

/-! # ANNS v1.2 p.516. Pulling back the restricted Fubini–Study form through the model -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff


open HolBundle.Presentation.Display

variable {X Y Z : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {C : Atlas Z}
    (L : HolBundle.Object A 1) (M : HolBundle.Object B 1) (N : HolBundle.Object C 1)
    {F : X ⟶ Y} {G : Y ⟶ Z} (hf : A.Regular B F) (hg : B.Regular C G)

include hf hg in
theorem jacobian_pair (a : L.data.Display) (b : M.data.Display) (c : N.data.Display)
    {x : X} (ha : x ∈ a.base) (hb : F x ∈ b.base) (hc : G (F x) ∈ c.base) :
    Jacobian.hol (along (F ≫ G) a c) (a.e x) =
      Jacobian.hol (along G b c) (b.e (F x)) * Jacobian.hol (along F a b) (a.e x) := by
  have h : along (F ≫ G) a c =ᶠ[𝓝 (a.e x)] along G b c ∘ along F a b := by
    have hu := a.e.continuousAt_symm (a.to_domain ha).1
    have hh : F (a.e.symm (a.e x)) ∈ b.e.source := by
      rw [a.e.left_inv (a.source ha)]
      exact b.source hb
    filter_upwards [(hf.continuous.continuousAt.comp hu).eventually
      (b.e.open_source.eventually_mem hh)] with z hz
    exact congrArg (c.e ∘ G) (b.e.left_inv hz).symm
  have hd : DifferentiableAt ℂ (along G b c) (along F a b (a.e x)) := by
    rw [along_value a b F ha]
    exact (along_at hg b c hb hc).differentiableAt
  have he := Jacobian.hol_comp hd (along_at hf a b ha hb).differentiableAt
  rw [along_value a b F ha] at he
  rw [← he,Jacobian.hol,Jacobian.hol,h.fderiv_eq]

theorem twice_pull (v : N.data.RealForms ⊤ 2) :
    M.data.pullReal L.data (F:=F) hf ⊤ 2 (N.data.pullReal M.data (F:=G) hg ⊤ 2 v) =
      N.data.pullReal L.data (F:=F ≫ G) (hg.comp hf) ⊤ 2 v := by
  apply real_ext
  intro a x ha _
  obtain ⟨b,hb⟩ := M.data.displays_cover (F x)
  obtain ⟨c,hc⟩ := N.data.displays_cover (G (F x))
  rw [M.data.pullReal_at L.data (F:=F) hf _ a b ha hb trivial,
    N.data.pullReal_at M.data (F:=G) hg _ b c hb hc trivial,
    N.data.pullReal_at L.data (F:=F ≫ G) (hg.comp hf) v a c ha hc trivial,
    jacobian_pair L M N hf hg a b c ha hb hc,back_mul]
  rfl

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
