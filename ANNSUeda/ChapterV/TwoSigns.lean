module

public import ANNSUeda.ChapterV.PeakOnSurface
public import ANNSUeda.ChapterV.CurveBox

/-! # ANNS V.4.6(ii). The maximum principle from a pair of auxiliary functions. -/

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

theorem smooth_connected_end (hs : Regular Z) (hc : IsCompact Z) (hk : IsPreconnected Z) :
    ConnectedEnd Z :=
  connected_end hk (ANNS.ChapterIV.SmoothCurve.empty hs hc)
    (fun _ hx _ hh => curve_box hs hx hh)

/-- A positive Levi form supplies the barrier for moving maxima.
A single negative direction suffices for control from the outer boundary. -/
theorem constant_of_two_signs [NeBot (punctured Z)]
    (hc : IsCompact Z) (he : ConnectedEnd Z) (ho : IsOpen U) (hz : Z ⊆ U)
    (hp : Strong (U \ Z) φ) (hd : Diverges Z φ)
    (hn : Negative (U \ Z) ψ) (hd' : Diverges Z ψ)
    (hu : Psh (U \ Z) u) (hl : Slower Z u ψ) : Constant Z u := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  obtain ⟨W,hw,hz',hs,hh⟩ := shrink hd'.positive (ho.mem_nhdsSet.mpr hz)
  have hsub : W \ Z ⊆ U \ Z := fun _ hx => ⟨hs hx.1,hx.2⟩
  obtain ⟨K,D,hK,hi,hD,hkd,hdw,hcap⟩ :=
    superlevel hc hw hz' (hp.1.continuousOn.mono hsub) hd
  have hs' := hdw.trans hsub
  have hmax := hn.outer hu hc.isClosed hK hi (hkd.trans hs')
    (fun x hx => (hh x (hdw (hkd hx))).le) hd' hl
  exact (hp.mono hs').outer_constant (PshOn.mono hu hs') hD hkd hcap he hc.isClosed hK hi hmax

theorem StrongEnd.constant (hp : StrongEnd Z a) (hn : NegativeEnd Z b)
    (hs : Regular Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (hr : Radius Z r) (ha : 0 < a) (hb : 0 < b)
    (hu : PshGerm Z u) (hl : Slower Z u (power r b)) : Constant Z u := by
  let _ := punctured_neBot hk.nonempty (ANNS.ChapterIV.SmoothCurve.empty hs hc)
  obtain ⟨P,φ,ho,hz,hp,ht⟩ := hp
  obtain ⟨N,ψ,ho',hz',hn,ht'⟩ := hn
  obtain ⟨G,hg,hz'',hu⟩ := hu
  have hcmp := (hr.transverse_iff hc ha.le).mp ht
  have hcmp' := (hr.transverse_iff hc hb.le).mp ht'
  apply constant_of_two_signs hc (smooth_connected_end hs hc hk.isPreconnected)
    ((ho.inter ho').inter hg) (subset_inter (subset_inter hz hz') hz'')
    (hp.mono (fun _ h => ⟨h.1.1.1,h.2⟩)) (hcmp.diverges (hr.scale.diverges ha))
    (hn.mono (fun _ h => ⟨h.1.1.2,h.2⟩)) (hcmp'.diverges (hr.scale.diverges hb))
    (PshOn.mono hu (fun _ h => ⟨h.1.2,h.2⟩)) (hl.compare hcmp'.symm)

theorem StrongEnd.constant_transverse (hp : StrongEnd Z a) (hn : NegativeEnd Z b)
    (hs : Regular Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (ha : 0 < a) (hb : 0 < b) (hu : PshGerm Z u) (hl : Below Z b u) : Constant Z u := by
  obtain ⟨r,hr⟩ := metric_radius_exists hs hc
  exact hp.constant hn hs hc hk hr.radius ha hb hu ((hr.radius.below_iff hb.le).mp hl)

end
end ANNS.ChapterV
