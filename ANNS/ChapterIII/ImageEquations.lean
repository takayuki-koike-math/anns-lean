module

public import ANNS.ChapterIII.SubmersionCompletion
public import Oka.LocalImmersion

/-! # ANNS III.2.9. Independent equations for an immersion germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

open Function

/-- Complete the Jacobian of a holomorphic retraction to a linear isomorphism.
The extra coordinates applied to the displacement give equations for the image. -/
theorem image_equations {f : H m → H n} {u : H m}
    (hf : AnalyticAt ℂ f u) (hi : Injective (fderiv ℂ f u)) :
    ∃ r, n = r+m ∧ ∃ (g : H n → H m) (Q : H n → H r),
      AnalyticAt ℂ g (f u) ∧ g (f u) = u ∧ AnalyticAt ℂ Q (f u) ∧
      Surjective (fderiv ℂ Q (f u)) ∧ (∀ᶠ x in 𝓝 u, Q (f x) = 0) ∧
      ∀ᶠ y in 𝓝 (f u), Q y = 0 ↔ y = f (g y) := by
  obtain ⟨g,hg,hl⟩ := Oka.Stein.inverse_germ hf hi
  have he : g ∘ f =ᶠ[𝓝 u] id := hl
  have hp := hl.self_of_nhds
  have hs : Surjective (fderiv ℂ g (f u)) := by
    have hd := (hg.differentiableAt.hasFDerivAt.comp u hf.differentiableAt.hasFDerivAt).fderiv
    rw [he.fderiv_eq,fderiv_id] at hd
    exact fun w ↦ ⟨_,DFunLike.congr_fun hd.symm w⟩
  obtain ⟨r,hn,P,hP⟩ := complete_rows _ hs
  let Q := fun y ↦ P (y - f (g y))
  have hh : AnalyticAt ℂ f (g (f u)) := hp.symm ▸ hf
  have hQ : AnalyticAt ℂ Q (f u) :=
    (P.analyticAt _).comp (analyticAt_id.sub (hh.comp hg))
  refine ⟨r,hn,g,Q,hg,hp,hQ,?_,?_,?_⟩
  · have hd := P.hasFDerivAt.comp (f u) ((hasFDerivAt_id _).sub
      (hh.differentiableAt.hasFDerivAt.comp (f u) hg.differentiableAt.hasFDerivAt))
    rw [show fderiv ℂ Q (f u) = _ from hd.fderiv]
    intro w
    obtain ⟨v,hv⟩ := hP.2 (w,0)
    have hv₁ : P v = w := congrArg Prod.fst hv
    have hv₂ : (fderiv ℂ g (f u)) v = 0 := congrArg Prod.snd hv
    refine ⟨v,?_⟩
    change P (v - (fderiv ℂ f (g (f u))) ((fderiv ℂ g (f u)) v)) = w
    rw [hv₂,map_zero,sub_zero,hv₁]
  · filter_upwards [hl] with x hx
    simp only [Q,hx,sub_self,map_zero]
  · have hc := (P.analyticAt (f u)).prod hg
    have hd := (P.hasFDerivAt.prodMk hg.differentiableAt.hasFDerivAt).fderiv
    obtain ⟨R,_,hR⟩ := Oka.Stein.inverse_germ hc (by rw [hd]; exact hP.1)
    have h₁ : ∀ᶠ y in 𝓝 (f u), g (f (g y)) = g y :=
      hg.continuousAt.eventually (by rw [hp]; exact hl)
    have h₂ := (hh.continuousAt.comp hg.continuousAt).eventually
      (show ∀ᶠ y in 𝓝 (f (g (f u))), R (P y,g y) = y by rw [hp]; exact hR)
    filter_upwards [hR,h₁,h₂] with y hy hy₁ hy₂
    change R (P y,g y) = y at hy
    rw [show Q y = P y - P (f (g y)) from map_sub P _ _,sub_eq_zero]
    refine ⟨fun e ↦ ?_,fun e ↦ congrArg P e⟩
    change R (P (f (g y)),g (f (g y))) = f (g y) at hy₂
    rw [← e,hy₁,hy] at hy₂
    exact hy₂

end Slice

end ANNS.ChapterIII.ComplexGeometry
