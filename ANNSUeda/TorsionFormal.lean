module

public import ANNSUeda.Normal

/-! # ANNS IV.8.13. Independent jets give the formal Picard identity in the torsion case. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

open Ueda.Manuscript (infiniteType_iff_prepared)
set_option Elab.async false
set_option maxHeartbeats 4700000

theorem torsion_formal (hk : _root_.IsConnected C) (hu : Unitary hs hc)
    (ht : Torsion hs hc) (hi : InfiniteType C)
    (L : Ordinary.ExtensionOf (Pic C) (normal hs hc)) :
    FormalType hs hc L := by
  let hC := hs.reduced hc.isClosed
  let hmax : Background.CompactReducedNormRigidity X :=
    Ueda.Normalization.compactReducedNormRigidity_proved
  let hN := Background.surfacePointNoetherian_unconditional X
  let hM : Background.SurfaceMontel X := Background.surfaceMontel_proved
  let B := facts X
  let := (Pic C).group
  obtain ⟨hm,Λ,V,hV,T,htn,_,hmixed⟩ :=
    exists_exact_order_model_from_ordinary_picard B (Background.surfaceFlatNeighborhoodExtension X)
      hN hmax hM C hC hc hk.nonempty (Pic C) _ (presentation hs hc) hu ht
  let : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hc
  obtain ⟨R,hR,H,t,A,G,_⟩ := hmixed
  let := hR
  let F := recoveredCenterFraming B hC V hV T
  let m := exponent hs hc
  have hpow : F.normalClass ^ m = 1 :=
    (congrArg (fun x => x ^ m) (T.recovered_normal_class (Iso.refl _)
      (Conormal.classical_biduality C hC B.cartier B.reduced)
      (fun x : C => (B.cartier C hC x).some.toPrincipal))).trans htn
  have hh := (F.extended_torsion_iff H m).mp hpow
  let P := G.torsionPreparedFromFraming (F.extendedFraming H) hN hmax hC hc hM m hm hh
  let hcost := G.torsionControlFromFraming (F.extendedFraming H) hN hmax hC hc hM m hm hh
  have he : Formal.normalLineClass P = H.normalModel.formalClass :=
    Formal.normalLineClass_of_ambient_refinement P H.domain H.isOpen H.covers H.transition
      G.cover.source G.cover.subordinate (by intro i j p;rfl)
  have hext := constructed_extension_matches_arbitrary B hC V hV T (Pic C) _
    (presentation hs hc) hmax hc H L
  have hj := infiniteType_iff_prepared B.cartier B.reduced P hC L.val
    G.cover.center_has_empty_interior (he.trans hext)
  have had : ∀ W,P.admissible W := fun _ => trivial
  apply hj.mpr
  exact (Formal.picardComparison_iff_infiniteType P G.cover.center_has_empty_interior
    hmax hC had hcost).mpr (Prepared.infinite P hs hi had)

end
end ANNS.ChapterIV.SmoothCurve
