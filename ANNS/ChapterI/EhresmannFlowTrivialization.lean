module

public import ANNS.ChapterI.FlowAffineCoordinate
public import ANNS.ChapterI.FlowCompactBand

/-! # The explicit one-dimensional flow trivialization in ANNS I.8.7

Given a smooth lift of the unit base vector field and a common flow band,
this constructs the homeomorphism of the actual fiber subspaces. The local
lift itself and the global smooth fiber atlas are not assumed to be constructed
by this module; those are the remaining geometric steps of I.8.7.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Manifold

namespace ANNS.EhresmannFlowTrivialization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {v : (x : M) → TangentSpace 𝓘(ℝ,E) x} {U : Set (ℝ × M)} {φ : ℝ × M → M}
    {f : M → ℝ} {ε : ℝ}
    (hε : 0<ε) (hφ : ANNS.ManifoldLocalFlows.IsFlow v U φ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hfv : ∀ x,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x (v x)=1)
    (hbox : Ioo (-ε) ε ×ˢ (f ⁻¹' Ioo (-ε) ε) ⊆ U)

def toProduct (x : f ⁻¹' Ioo (-ε) ε) : Ioo (-ε) ε × {x : M // f x=0} :=
  (⟨f x,x.2⟩,⟨φ (-f x,x),by
    have hm : (-f x,x.1) ∈ U := hbox ⟨⟨by linarith [x.2.2],by linarith [x.2.1]⟩,x.2⟩
    rw [hφ.affine_coordinate hf hfv hm]
    exact add_neg_cancel _⟩)

def fromProduct (z : Ioo (-ε) ε × {x : M // f x=0}) : f ⁻¹' Ioo (-ε) ε :=
  ⟨φ (z.1,z.2),by
    have h0 : f z.2 ∈ Ioo (-ε) ε := by rw [z.2.2]; exact ⟨neg_neg_of_pos hε,hε⟩
    have he := hφ.affine_coordinate hf hfv (hbox ⟨z.1.2,h0⟩)
    change f (φ (z.1,z.2)) ∈ Ioo (-ε) ε
    rw [he,z.2.2,zero_add]
    exact z.1.2⟩

theorem left_inverse (x : f ⁻¹' Ioo (-ε) ε) :
    fromProduct hε hφ hf hfv hbox (toProduct hφ hf hfv hbox x)=x := by
  apply Subtype.ext
  have hm : (-f x,x.1) ∈ U := hbox ⟨⟨by linarith [x.2.2],by linarith [x.2.1]⟩,x.2⟩
  have hz := (toProduct hφ hf hfv hbox x).2.2
  change f (φ (-f x,x))=0 at hz
  have h0 : f (φ (-f x,x)) ∈ Ioo (-ε) ε := by
    rw [hz]
    exact ⟨neg_neg_of_pos hε,hε⟩
  change φ (f x,φ (-f x,x))=x
  rw [hφ.add (f x) (-f x) x hm (by simpa using hφ.zero_mem x) (hbox ⟨x.2,h0⟩),
    add_neg_cancel,hφ.initial]

theorem right_inverse (z : Ioo (-ε) ε × {x : M // f x=0}) :
    toProduct hφ hf hfv hbox (fromProduct hε hφ hf hfv hbox z)=z := by
  have h0 : f z.2 ∈ Ioo (-ε) ε := by rw [z.2.2]; exact ⟨neg_neg_of_pos hε,hε⟩
  have hm : ((z.1 : ℝ),(z.2 : M)) ∈ U := hbox ⟨z.1.2,h0⟩
  have he : f (φ (z.1,z.2))=z.1 := by
    simpa only [z.2.2,zero_add] using hφ.affine_coordinate hf hfv hm
  apply Prod.ext
  · exact Subtype.ext he
  · apply Subtype.ext
    change φ (-f (φ (z.1,z.2)),φ (z.1,z.2))=z.2
    rw [he,hφ.add (-z.1) z.1 z.2 hm (by simpa using hφ.zero_mem z.2)
      (hbox ⟨⟨by linarith [z.1.2.2],by linarith [z.1.2.1]⟩,by
        change f (φ (z.1,z.2)) ∈ Ioo (-ε) ε
        rw [he]
        exact z.1.2⟩),
      neg_add_cancel,hφ.initial]

def homeomorph : (f ⁻¹' Ioo (-ε) ε) ≃ₜ (Ioo (-ε) ε × {x : M // f x=0}) where
  toFun := toProduct hφ hf hfv hbox
  invFun := fromProduct hε hφ hf hfv hbox
  left_inv := left_inverse hε hφ hf hfv hbox
  right_inv := right_inverse hε hφ hf hfv hbox
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (hf.continuous.comp continuous_subtypeVal).subtype_mk _
    · apply Continuous.subtype_mk
      apply hφ.smooth.continuousOn.comp_continuous
        (((hf.continuous.comp continuous_subtypeVal).neg).prodMk continuous_subtypeVal)
      intro x
      change (-f x,x.1) ∈ U
      exact hbox ⟨⟨by linarith [x.2.2],by linarith [x.2.1]⟩,x.2⟩
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply hφ.smooth.continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
    intro z
    change ((z.1 : ℝ),(z.2 : M)) ∈ U
    apply hbox
    refine ⟨z.1.2,?_⟩
    change f z.2 ∈ Ioo (-ε) ε
    rw [z.2.2]
    exact ⟨neg_neg_of_pos hε,hε⟩

theorem homeomorph_first (x : f ⁻¹' Ioo (-ε) ε) :
    ((homeomorph hε hφ hf hfv hbox x).1 : ℝ)=f x := rfl

include hφ hf hbox in
theorem smooth_forward_formula :
    ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (f x,φ (-f x,x))) (f ⁻¹' Ioo (-ε) ε) := by
  apply hf.contMDiffOn.prodMk
  apply hφ.smooth.comp (hf.neg.prodMk contMDiff_id).contMDiffOn
  intro x hx
  exact hbox ⟨⟨by linarith [hx.2],by linarith [hx.1]⟩,hx⟩

include hε hφ hbox in
theorem smooth_inverse_formula :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ φ
      (Ioo (-ε) ε ×ˢ {x : M | f x=0}) := by
  apply hφ.smooth.mono
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  apply hbox
  refine ⟨ht,?_⟩
  change f x ∈ Ioo (-ε) ε
  rw [hx]
  exact ⟨neg_neg_of_pos hε,hε⟩

end ANNS.EhresmannFlowTrivialization
