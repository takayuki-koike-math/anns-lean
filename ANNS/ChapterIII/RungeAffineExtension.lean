module

public import ANNS.ChapterIII.RungeAffineImage

/-! # ANNS III.2.179. Entire extensions on an affine chart of an embedded manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

variable [Nonempty X]

theorem restrict_affine (hF : A.Embedding B F) (ha : B.Admits a)
    (ht : a.e.target = univ)
    (hf : ∀ x, F x ∈ a.e.source → A.Good f x) :
    Oka.Cartan.LocalRestriction (a.e.symm ⁻¹' range F) (f ∘ invFun F ∘ a.e.symm) := by
  rintro z ⟨x,hx⟩
  have hz : z ∈ a.e.target := ht.symm ▸ mem_univ _
  have hu : F x ∈ a.e.source := hx.symm ▸ a.e.map_target hz
  obtain ⟨G,hg,he⟩ := (hF.immersion x).retraction
  have h0 : G (F x) = x := he.eq_of_nhds
  have g : B.Good (f ∘ G) (F x) :=
    (show A.Good f (G (F x)) from h0.symm ▸ hf x hu).comp hg
  have ho : ∀ᶠ y in 𝓝 (F x), y ∈ range F → G y = invFun F y := by
    apply hF.on_image
    filter_upwards [he] with y hy
    exact hy.trans (leftInverse_invFun hF.embedding.injective y).symm
  have hzz : a.e (F x) = z := by rw [hx,a.e.right_inv hz]
  refine ⟨(f ∘ G) ∘ a.e.symm,hzz ▸ (good_iff ha hu).mp g,?_⟩
  filter_upwards [show ∀ᶠ w in 𝓝 z,a.e.symm w ∈ range F → G (a.e.symm w) =
      invFun F (a.e.symm w) from hzz ▸ (a.e.tendsto_symm hu).eventually ho] with w hw h
  exact congrArg f (hw h)

theorem extend_affine (hF : A.ProperEmbedding B F) (ha : B.Admits a)
    (ht : a.e.target = univ) (hf : ∀ x, F x ∈ a.e.source → A.Good f x) :
    ∃ g : H a.dim → ℂ, AnalyticOnNhd ℂ g univ ∧
      ∀ x,F x ∈ a.e.source → g (a.e (F x)) = f x := by
  obtain ⟨g,hg,he⟩ := Oka.Cartan.entire_extension_of_germs (analytic_image hF ha ht)
    (restrict_affine hF.toEmbedding ha ht hf)
  refine ⟨g,hg,fun x hx => ?_⟩
  have h : a.e (F x) ∈ a.e.symm ⁻¹' range F := ⟨x,(a.e.left_inv hx).symm⟩
  rw [he h,comp_apply,comp_apply,a.e.left_inv hx,leftInverse_invFun hF.embedding.injective x]

end ANNS.ChapterIII.CurveRunge
