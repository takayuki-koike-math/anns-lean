module

public import ANNS.ChapterI.CarlemanCrossing
public import ANNS.ChapterI.CarlemanSeparator

/-! # Weak unique continuation for coupled systems with smooth real divergence principal part
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

def LocalBound (f : ι → Scalar n) (x : X n) :=
  ∃ (a : Mat n) (K : ℝ),Regular a ∧ Positive a x ∧ 0 ≤ K ∧
    (∀ᶠ y in 𝓝 x,∀ j,ContDiffAt ℝ ∞ (f j) y) ∧ ∀ᶠ y in 𝓝 x,Inequality a f K y

theorem propagate {U : Set (X n)} (ho : IsOpen U) (hu : IsPreconnected U)
    (h : ∀ y ∈ U,LocalBound f y) (hx : x ∈ U) (hz : ZeroNear f x) :
    ∀ y ∈ U,ZeroNear f y := by
  let V := {y | ZeroNear f y}
  have he : U ⊆ V ∪ (closure V)ᶜ := by
    intro z hzu
    by_cases h₀ : z ∈ closure V
    · left
      by_contra hn
      obtain ⟨y,hy,hn',c,hyc,hs⟩ := contact ho hzu h₀ hn
      obtain ⟨b,k,hb,hp,hk,hf,hi⟩ := h _ hy
      exact hn' (cross hb hp (separator_smooth c y) (separator_zero c y)
        (separator_regular hyc) hk hf hi hs)
    · exact .inr h₀
  intro y hy
  rcases he hy with hy' | hy'
  · exact hy'
  obtain ⟨z,_,hz₁,hz₂⟩ := hu V (closure V)ᶜ (open_zero f) isClosed_closure.isOpen_compl
    he ⟨x,hx,hz⟩ ⟨y,hy,hy'⟩
  exact (hz₂ (subset_closure hz₁)).elim

theorem localBound_congr {g : ι → Scalar n} (h : LocalBound g x)
    (he : ∀ i,f i =ᶠ[𝓝 x] g i) : LocalBound f x := by
  obtain ⟨b,k,hb,hp,hk,hf,hi⟩ := h
  have h' := eventually_all.mpr fun i ↦ eventually_eventually_nhds.mpr (he i)
  refine ⟨b,k,hb,hp,hk,?_,?_⟩
  · filter_upwards [h',hf] with y hy hy' i
    exact (hy' i).congr_of_eventuallyEq (hy i)
  · filter_upwards [h',hi] with y hy hy'
    exact inequality_congr hy' (fun _ _ ↦ .rfl) (fun i ↦ (show f i =ᶠ[𝓝 y] g i from hy i).symm)

end ANNS.Carleman
