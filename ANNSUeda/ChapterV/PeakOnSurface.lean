module

public import ANNSUeda.ChapterV.Superlevel
public import ANNSUeda.ChapterV.NoLastPeak
public import ANNSUeda.ChapterV.PeakDisc
public import ANNSUeda.ChapterV.NegativeControl

/-! # ANNS V.4.6(ii). Constancy once a maximum is attained on the punctured superlevel. -/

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

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}
open scoped Laplacian
variable {U K V : Set X} {x : X} {f : X → WithBot ℝ}

theorem Strong.constancy (hp : Strong V φ) (hu : PshOn V f)
    (ho : IsOpen V) (hs : K \ Z ⊆ V)
    (hcap : ∀ z ∈ K \ Z,∀ y ∈ V,φ z ≤ φ y → y ∈ K \ Z)
    (he : ConnectedEnd Z) (hz : IsClosed Z)
    (hk : IsCompact K) (hi : Z ⊆ interior K)
    (hx : x ∈ K \ Z) (hm : IsMaxOn f (K \ Z) x) :
    ∀ᶠ z in punctured Z,f z = f x := by
  refine movable_peaks he hz hk hi (hu.upper.mono hs) (hp.1.continuousOn.mono hs) hx hm ?_ ?_
  · intro z hz hmax
    exact hu.local_maximum (ho.mem_nhds (hs ⟨interior_subset hz.1,hz.2⟩)) hmax
  intro z hz heq
  have hmax : ∀ y ∈ V,φ z ≤ φ y → f y ≤ f z :=
    fun y hy h => (hm (hcap z hz y hy h)).trans_eq heq.symm
  obtain ⟨y,hy,hlt,hh⟩ := hp.move_max (ho.mem_nhds (hs hz)) hu hmax
  exact ⟨y,hcap z hz y hy hlt.le,hlt,hh⟩

theorem Strong.outer_constant (hp : Strong V φ) (hu : Psh V u)
    (ho : IsOpen V) (hs : K \ Z ⊆ V)
    (hcap : ∀ z ∈ K \ Z,∀ y ∈ V,φ z ≤ φ y → y ∈ K \ Z)
    (he : ConnectedEnd Z) (hz : IsClosed Z)
    (hk : IsCompact K) (hi : Z ⊆ interior K)
    (hm : OuterControl Z K u) : Constant Z u := by
  obtain ⟨z,hz',hn,hmax⟩ := hm
  have h := hp.constancy hu ho hs hcap he hz hk hi (x := z) ⟨hz'.1,hn⟩
    (fun _ h => WithBot.coe_le_coe.mpr (hmax h))
  exact ⟨u z,h.mono fun _ h => WithBot.coe_injective h⟩

end
end ANNS.ChapterV
