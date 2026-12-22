module

public import ANNS.ChapterIII.PerezContactTransport
public import ANNS.ChapterIII.RiemannMapTheorem

/-! # ANNS III.3.24. Filling the transported annulus gives a larger invariant domain. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open Collar

variable {η : Circle ≃ₜ Circle} {p : PreservesUnitOrientation η} {u : Circle}

theorem larger_domain (ex : ExteriorHolomorphic K h) (k : SiegelCompactum f K)
    (i : K ⊆ U) (a : RealAnalytic η p) (v : Univalent η H)
    (b : ∀ᶠ z in outside, 1 < ‖H z‖ ∧ h (H z) ∈ U ∧
      f (h (H z)) = h (H ((u:ℂ)*z))) :
    ∃ V, K ⊂ V ∧ V ⊆ U ∧ IsOpen V ∧ IsSimplyConnected V ∧ MapsTo f V V := by
  obtain ⟨W,o,t,d,j⟩ := v.neighborhood
  have w : ∀ᶠ z in outside, z ∈ W := around (fun x => o.mem_nhds (t x))
  obtain ⟨R,l,r⟩ := extract (w.and b)
  have hs : MapsTo H (ringSet R) h.source := fun z hz =>
    ex.source_iff.mpr (r z hz).2.1
  have hd : AnalyticOnNhd ℂ (h ∘ H) (ringSet R) :=
    fun z hz => (ex.regular _ (hs hz)).comp (d _ (r z hz).1)
  have hj : InjOn (h ∘ H) (ringSet R) :=
    h.injOn.comp (j.mono (fun _ hz => (r _ hz).1)) hs
  let e := (Uniformization.biholomorphic (open_ring R) hd hj).homeo
  have eq : ∀ z, e z = h (H z) := fun _ => rfl
  have he : Param K e R :=
    ⟨l,Subset.rfl,fun z hz => ex.avoids (r z hz).2.1,
      fun _ m => compact_inside ex.toExterior k.compact a v.toExtends eq m⟩
  have hc := he.simply_connected (approaches ex.toExterior a v.toExtends eq)
    k.compact ex.toExterior
  refine ⟨domain K e R,he.larger,union_subset i ?_,he.open_domain l le_rfl,hc,?_⟩
  · exact image_subset_iff.mpr (fun z hz => (r z hz).2.2.1)
  rintro x (hx|⟨z,hz,rfl⟩)
  · exact Or.inl (image_subset_iff.mp k.invariant.subset hx)
  have hu : (u:ℂ)*z ∈ ringSet R := by
    have n : ‖(u:ℂ)*z‖ = ‖z‖ := by rw [norm_mul,Circle.norm_coe,one_mul]
    exact ⟨n.symm ▸ hz.1,n.symm ▸ hz.2⟩
  exact Or.inr ⟨_,hu,(r z hz).2.2.2.symm⟩

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
