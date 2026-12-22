module

public import ANNS.ChapterIII.RiemannMapExtremal
public import ANNS.ChapterIII.RiemannMapSquare

/-! # ANNS III.2.176. Omitted values give a strict improvement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem improve (ho : IsOpen U) (hs : IsSimplyConnected U)
    (ha : a ∈ U) (hb : b ∈ U) (hne : b ≠ a)
    (h : Candidate U a f) (hw : w ∈ unit) (hw' : w ∉ f '' U) :
    ∃ g,Candidate U a g ∧ ‖f b‖ < ‖g b‖ := by
  let q := flip w ∘ f
  have hq : AnalyticOnNhd ℂ q U :=
    fun x hx => (flip_analytic hw _ (h.maps hx)).comp (h.analytic x hx)
  have hm : MapsTo q U unit := fun _ hx => flip_mem hw (h.maps hx)
  have hi : InjOn q U := (flip_inj hw).comp h.inj h.maps
  have hn : 0 ∉ q '' U := by
    rintro ⟨x,hx,e⟩
    exact hw' ⟨x,hx,flip_inj hw (h.maps hx) hw (e.trans (flip_self w).symm)⟩
  obtain ⟨u,hu,hu',hi',he⟩ := square_root ho hs hq hi hm hn
  let g := flip (u a) ∘ u
  have hg : Candidate U a g := normalize ha hu hu' hi'
  have e (x : ℂ) (hx : x ∈ U) : fold w (u a) (g x) = f x := by
    change flip w ((flip (u a) (flip (u a) (u x)))^2) = _
    rw [flip_flip (hu' ha) (hu' hx),he]
    exact flip_flip hw (h.maps hx)
  have e₀ : fold w (u a) 0 = 0 := by
    exact (congrArg (fold w (u a)) hg.zero.symm).trans ((e a ha).trans h.zero)
  have ht := strict_schwarz (fold_analytic hw (hu' ha)) (fold_maps hw (hu' ha)) e₀
    (fold_collision w (hu' ha)) (hg.maps hb) (by rw [e b hb]; exact h.ne ha hb hne)
  rw [e b hb] at ht
  exact ⟨g,hg,ht⟩

theorem maximal_onto (ho : IsOpen U) (hs : IsSimplyConnected U)
    (ha : a ∈ U) (hb : b ∈ U) (hne : b ≠ a)
    (h : Candidate U a f) (hm : ∀ g,Candidate U a g → ‖g b‖ ≤ ‖f b‖) :
    f '' U = unit := by
  refine Subset.antisymm h.maps.image_subset fun y hy => ?_
  by_contra hw
  obtain ⟨g,hg,e⟩ := improve ho hs ha hb hne h hy hw
  exact (hm g hg).not_gt e

end ANNS.ChapterIII.Uniformization
