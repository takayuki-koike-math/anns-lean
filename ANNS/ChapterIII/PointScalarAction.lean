module

public import ANNS.ChapterIII.ChernProductForms
public import ANNS.ChapterIII.PointGeometricValue

/-! # ANNS III.2.142, (198)–(199). Testing the top degree current with a scalar cutoff -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

variable (a : P.Display)

theorem scalar_test {f : X → ℂ} (hf : P.SmoothOn ⊤ f)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ a.base) (he : ∀ x ∉ K,f x = 0) :
    ∃ φ : Bidegree.Test a.domain,∀ z ∈ a.domain,φ z = f (a.e.symm z) := by
  obtain ⟨χ,_,hχ⟩ := bump (hk.image_of_continuousOn (a.e.continuousOn.mono
    (show K ⊆ a.e.source from hs.trans a.source))) (show a.e '' K ⊆ a.domain from by
      rintro _ ⟨x,hx,rfl⟩
      exact a.to_domain (hs hx))
  refine ⟨Bidegree.weighted (f ∘ a.e.symm) (hf ⟨a,le_top⟩) (complexify a.domain χ),?_⟩
  intro z hz
  rw [weighted_apply,Function.comp_apply,complexify_eval]
  by_cases hy : a.e.symm z ∈ K
  · rw [hχ z ⟨_,hy,a.e.right_inv hz.1⟩,Complex.ofReal_one,mul_one]
  rw [he _ hy,zero_mul]

theorem scalar_action {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (φ : Bidegree.Test a.domain)
    (he : ∀ z ∈ a.domain,φ z = f (a.e.symm z))
    (β : H a.dim ≃L[ℂ] ℂ × H 0) (T : Forms P 2) :
    localAction T a (read a (Hodge.scale (inFrames P (ChernProduct.unitForm A)) hf)) =
      rowAction β (T.val a) φ := by
  let η := Bidegree.rowTest (A:= fun _ => projRows β) (fun _ _ => contDiffOn_const) φ
  have ht : read a (Hodge.scale (inFrames P (ChernProduct.unitForm A)) hf) =
      includeForm a.domain η := by
    apply evaluate_ext
    intro z hz
    unfold Pairing.read η
    rw [Hodge.scale_apply _ _ _ hz,Bidegree.rowTest_apply _ _ hz,he _ hz,
      Bidegree.test_product,List.ofFn_zero,List.prod_nil]
    exact congrArg (f (a.e.symm z) • ·) (show evaluate a.domain z 1 = 1 from
      map_one (Connection.ev ⟨_,hz⟩))
  rw [ht,localAction,LinearMap.comp_apply,retract_eq]
  rfl


end ANNS.ChapterIII.ComplexGeometry.CurveMass