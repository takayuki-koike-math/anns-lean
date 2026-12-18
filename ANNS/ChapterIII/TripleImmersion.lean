module

public import ANNS.ChapterIII.TriplePolynomial

/-! # ANNS III.2.92. A local holomorphic immersion whose eighth powers give the quartic map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem quartic_left (hx : poly x ≠ 0) :
    ∃ L : H 2 → H 2, AnalyticAt ℂ L (quartic x) ∧ L ∘ quartic =ᶠ[𝓝 x] id := by
  obtain ⟨g,hg,he,_⟩ := branch hx (by decide : 0 < 4)
  have hg' : AnalyticAt ℂ (g ∘ poly) (quartic x) :=
    (show AnalyticAt ℂ g (poly (quartic x)) by rwa [poly_quartic]).comp (poly_analytic _)
  have hn : (g ∘ poly) (quartic x) ≠ 0 := by
    rw [Function.comp_apply,poly_quartic,he.self_of_nhds]
    exact hx
  refine ⟨fun w ↦ (g (poly w))⁻¹ • w,(hg'.inv hn).smul analyticAt_id,?_⟩
  filter_upwards [(poly_analytic x).continuousAt.eventually he,
    (poly_analytic x).continuousAt.eventually_ne hx] with y hy hn'
  rw [Function.comp_apply,id_eq,poly_quartic,hy,quartic,inv_smul_smul₀ hn']

theorem immersion (hx : poly x ≠ 0) :
    ∃ G : H 2 → H 2, AnalyticAt ℂ G x ∧ Function.Injective (fderiv ℂ G x) ∧
      eighth ∘ G =ᶠ[𝓝 x] quartic := by
  choose r hr he using fun i ↦ root_eight (quartic_ne hx i)
  let G : H 2 → H 2 := fun w i ↦ r i (quartic w i)
  have hc (i) := (coord (quartic x) i).comp (quartic_analytic x)
  have hg : AnalyticAt ℂ G x :=
    (analyticAt_pi_iff (f := fun i w ↦ G w i)).mpr fun i ↦ (hr i).comp (f := fun w ↦ quartic w i) (hc i)
  have hm : eighth ∘ G =ᶠ[𝓝 x] quartic := by
    have h : ∀ᶠ y in 𝓝 x,∀ i, r i (quartic y i)^8 = quartic y i :=
      eventually_all.mpr fun i ↦ (hc i).continuousAt.eventually (he i)
    exact h.mono fun y hy ↦ funext hy
  obtain ⟨L,hl,hi⟩ := quartic_left hx
  have hl' : AnalyticAt ℂ (L ∘ eighth) (G x) :=
    (show AnalyticAt ℂ L (eighth (G x)) by rw [show eighth (G x) = quartic x from hm.eq_of_nhds]; exact hl).comp (eighth_analytic _)
  have hinv : (L ∘ eighth) ∘ G =ᶠ[𝓝 x] id := (hm.fun_comp L).trans hi
  have hd := hinv.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hl'.differentiableAt hg.differentiableAt,fderiv_id] at hd
  exact ⟨G,hg,Function.LeftInverse.injective (g := fderiv ℂ (L ∘ eighth) (G x))
    (fun v ↦ DFunLike.congr_fun hd v),hm⟩

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
