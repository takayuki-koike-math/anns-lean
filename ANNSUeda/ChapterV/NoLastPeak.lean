module

public import ANNSUeda.ChapterV.PeakPropagation

/-! # ANNS V.4.6(ii). Compactness forces a family of movable peaks to approach the curve. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

variable {U K L : Set X} {Y : Type} [LinearOrder Y] {f : X → Y} {x : X} {M : Y}

/-- If the maximum set stays away from Z it is compact, so φ must have a
last value on it. This also deals with disconnected superlevel sets. -/
theorem movable_peaks (hc : ConnectedEnd Z) (hz : IsClosed Z)
    (hk : IsCompact K) (hi : Z ⊆ interior K) (hu : UpperSemicontinuousOn f (K \ Z))
    (hp : ContinuousOn φ (K \ Z)) (hx : x ∈ K \ Z) (hm : IsMaxOn f (K \ Z) x)
    (hl : ∀ z ∈ interior K \ Z,IsLocalMax f z → ∀ᶠ y in 𝓝 z,f y = f z)
    (hmove : ∀ z ∈ K \ Z,f z = f x → ∃ y ∈ K \ Z,φ z < φ y ∧ f y = f z) :
    ∀ᶠ z in punctured Z,f z = f x := by
  apply (peak_dichotomy hc hz hi hu (fun _ hz => hm hz) hl).resolve_right
  intro hsmall
  obtain ⟨W,ho,hs,hh⟩ := eventually_punctured.mp hsmall
  have hsub : K \ W ⊆ K \ Z := fun _ h => ⟨h.1,fun h' => h.2 (hs h')⟩
  have hoff {y : X} (hy : y ∈ K \ Z) (he : f y = f x) : y ∈ K \ W :=
    ⟨hy.1,fun h => (hh y ⟨h,hy.2⟩).ne he⟩
  have hpeak := compact_ge (hk.diff ho) (hu.mono hsub) (f x)
  obtain ⟨z,⟨hz',he⟩,hmax⟩ := hpeak.exists_isMaxOn ⟨x,hoff hx rfl,le_rfl⟩
    (hp.mono (fun _ h => hsub h.1))
  have hzx := le_antisymm (hm (hsub hz')) he
  obtain ⟨y,hy,hy',hy''⟩ := hmove z (hsub hz') hzx
  have heq := hy''.trans hzx
  exact hy'.not_ge (hmax ⟨hoff hy heq,heq.ge⟩)

end
end ANNS.ChapterV
