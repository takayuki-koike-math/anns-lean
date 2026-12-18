module

public import ANNS.ChapterIII.ClopenSide
public import ANNS.ChapterIII.SheetNumber

/-! # ANNS III.2.43. Connectedness and density upstairs, not just in the base of a finite covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

namespace ProjectionData

variable {U D : Set B} (P : ProjectionData π Z U d)

include P in
theorem dense_source :
    overSet π Z U ⊆ closure (overSet π Z (away U d)) := by
  rintro z ⟨hz,hy⟩
  have hπ := (P.finite _ hy).hol _ ⟨hz,rfl⟩
  have hf := P.dense _ hy _ ⟨hz,rfl⟩
  exact mem_closure_iff_frequently.mpr ((hf.and_eventually
    (hπ.continuousAt.eventually (P.base.eventually_mem hy))).mono
    fun _ hw ↦ ⟨hw.1.1,hw.2,hw.1.2⟩)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

include P in
theorem connected_source (C : Oka.Third.Chart π Z a t c d J) (hp : (ideal Z a).IsPrime)
    (hu : IsPreconnected U) (h0 : 0 ∈ U) :
    IsConnected (overSet π Z (away U d)) := by
  have hf : ∃ᶠ y in 𝓝 0, y ∈ away U d :=
    (C.cover.nz.and_eventually (P.base.eventually_mem h0)).mono fun _ hy ↦ ⟨hy.2,hy.1⟩
  have hc := (away_connected P.base hu P.analytic hf.exists).isPreconnected
  refine ⟨?_,?_⟩
  · obtain ⟨y,hy⟩ := hf.exists
    obtain ⟨z,hz,rfl⟩ := P.onto hy.1
    exact ⟨z,hz,hy⟩
  intro G H hg hh hcov hG hH
  by_contra hne
  have he (z) (hz : z ∈ overSet π Z (away U d)) : z ∈ G ↔ z ∉ H :=
    ⟨fun hg' hh' ↦ hne ⟨z,hz,hg',hh'⟩,fun hh' ↦ (hcov hz).resolve_right hh'⟩
  have hπ := C.dom.hol.continuousAt.tendsto
  rw [C.dom.center] at hπ
  have hs : SplitAt (patch π Z d) G H a := by
    filter_upwards [hπ.eventually (P.base.eventually_mem h0)] with z hz hz'
    exact he _ ⟨hz'.1,hz,hz'.2⟩
  have h := prime_separation (S := patch π Z d) hp (fun _ hz ↦ hz.1) (C.dense hp).dense C.clears hg hh hs
  exact h.elim (P.side_near hc hf C.dom.small hg hh he hG)
    (P.side_near hc hf C.dom.small hh hg (fun z hz ↦ by rw [he z hz,not_not]) hH)

include P in
theorem connected_all (C : Oka.Third.Chart π Z a t c d J) (hp : (ideal Z a).IsPrime)
    (hu : IsPreconnected U) (h0 : 0 ∈ U) : IsConnected (overSet π Z U) :=
  (P.connected_source C hp hu h0).subset_closure (fun _ h ↦ ⟨h.1,h.2.1⟩) P.dense_source

end ProjectionData

end ANNS.ChapterIII.Parametrization
