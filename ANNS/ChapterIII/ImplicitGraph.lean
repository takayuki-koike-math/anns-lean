module

public import ANNS.ChapterIII.SecondChain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # ANNS III.1.14. Actual graph on a neighborhood, with prescribed vertical derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Jet

open Set Filter Asymptotics Metric
open scoped Topology ContDiff Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E}

variable {P : E × ℝ → ℝ} {K : E → ℝ} {k : ℕ∞ω}

structure Graph (P : E × ℝ → ℝ) (K : E → ℝ) : Prop where
  zero : K 0 = 0
  equation : ∀ᶠ u in 𝓝 (0:E), P (u,K u) = 0
  iff_near : ∀ᶠ z in 𝓝 (0:E × ℝ), P z = 0 ↔ z.2 = K z.1

theorem implicit_graph [CompleteSpace E] (hk : k ≠ 0) (hp : ContDiffAt ℝ k P 0) (h0 : P 0 = 0)
    (hd : ∀ v, fderiv ℝ P 0 v = -v.2) :
    ∃ K : E → ℝ, ContDiffAt ℝ k K 0 ∧ Graph P K := by
  let G : E × ℝ → E × ℝ := fun p ↦ (p.1,-P p)
  have hg : ContDiffAt ℝ k G 0 := contDiffAt_fst.prodMk hp.neg
  have hG : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ (E × ℝ)).toContinuousLinearMap 0 := by
    have h := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk
      (hp.differentiableAt hk).hasFDerivAt.neg
    suffices (ContinuousLinearMap.fst ℝ E ℝ).prod (-(fderiv ℝ P 0)) =
        (ContinuousLinearEquiv.refl ℝ (E × ℝ)).toContinuousLinearMap by
      rw [this] at h
      exact h
    exact ContinuousLinearMap.ext fun p ↦ Prod.ext rfl (by
      change -fderiv ℝ P 0 p = p.2
      rw [hd,neg_neg])
  let e := hg.toOpenPartialHomeomorph G hG hk
  have e0 : e 0 = 0 := by change ((0:E),-P 0) = 0; simp [h0]
  have hs : (0:E × ℝ) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hG hk
  have ht : (0:E × ℝ) ∈ e.target := e0 ▸ e.map_source hs
  have hi : ContDiffAt ℝ k e.symm 0 := by
    have hi' : ContDiffAt ℝ k e.symm (e 0) := hg.to_localInverse hG hk
    rwa [e0] at hi'
  let K := fun u : E ↦ (e.symm (u,0)).2
  have hL : ContDiffAt ℝ k (fun u : E ↦ (u,(0:ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hK : ContDiffAt ℝ k K 0 := (hi.comp (f := fun u : E ↦ (u,0)) 0 hL).snd
  have hz : K 0 = 0 := congrArg Prod.snd ((congrArg e.symm e0.symm).trans (e.left_inv hs))
  have he : ∀ᶠ u in 𝓝 (0:E), P (u,K u) = 0 := by
    filter_upwards [hL.continuousAt.eventually (e.open_target.mem_nhds ht)] with u hu
    have h := e.right_inv hu
    have h₁ : (e.symm (u,0)).1 = u := congrArg Prod.fst h
    have h₂ : -P (e.symm (u,0)) = 0 := congrArg Prod.snd h
    have ee : (u,K u) = e.symm (u,0) := Prod.ext h₁.symm rfl
    rw [ee,← neg_eq_zero]
    exact h₂
  refine ⟨K,hK,hz,he,?_⟩
  have hc : ContinuousAt (Prod.fst : E × ℝ → E) 0 := continuousAt_fst
  filter_upwards [e.open_source.mem_nhds hs,hc.eventually he] with p hp' hh
  constructor
  · intro h
    have h' : e p = (p.1,0) := Prod.ext rfl (by change -P p = 0;rw [h,neg_zero])
    exact congrArg Prod.snd ((e.left_inv hp').symm.trans (congrArg e.symm h'))
  · intro h
    exact (show (p.1,K p.1) = p from Prod.ext rfl h.symm) ▸ hh

end ANNS.ChapterIII.Jet
