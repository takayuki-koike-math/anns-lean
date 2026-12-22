module

public import ANNSUeda.ChapterV.TwoSigns
public import ANNSUeda.ChapterV.LocalGrowth

/-! # ANNS V.4.6(ii). Uniform and pointwise formulations of the maximum argument. -/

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
variable [T2Space X]

local notation "Regular" => ANNS.ChapterIV.SmoothCurve.Smooth

theorem StrongEnd.constant_local (hp : StrongEnd Z a) (hn : NegativeEnd Z b)
    (hs : Regular Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (ha : 0 < a) (hb : 0 < b) (hu : PshGerm Z u) (hl : LocalBelow Z b u) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M :=
  (hp.constant_transverse hn hs hc hk ha hb hu (hl.below hb.le)).on_open

theorem StrongEnd.constant_limit (hp : StrongEnd Z a) (hn : NegativeEnd Z b)
    (hs : Regular Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (hr : Radius Z r) (ha : 0 < a) (hb : 0 < b) (hu : PshGerm Z u)
    (hl : Tendsto (fun x => u x * r x ^ b) (punctured Z) (𝓝 0)) : Constant Z u :=
  hp.constant_transverse hn hs hc hk ha hb hu ((hr.below_iff_tendsto hb.le).mpr hl)

theorem constant_of_normalized {m : ℕ} (hm : 0 < m)
    (hs : Regular Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (ho : IsOpen U) (hz : Z ⊆ U) (hφ : Strong (U \ Z) φ) (ht : NormalizedAt Z m φ)
    (hn : NegativeEnd Z b) (hb : 0 < b) (hu : PshGerm Z u) (hl : LocalBelow Z b u) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  have hp : StrongEnd Z (2*m) := ⟨U,φ,ho,hz,hφ,ht.transverse⟩
  exact hp.constant_local hn hs hc hk (by positivity) hb hu hl

end
end ANNS.ChapterV
