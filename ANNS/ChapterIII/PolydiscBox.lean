module

public import ANNS.ChapterIII.ProjectionCoordinates
public import ANNS.ChapterIII.RamifiedDescription

/-! # ANNS III.2.43. Control of the two centred polydiscs after a single fixed linear change -/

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

open Metric

def disc (m : ℕ) (r : ℝ) := ball (0 : Space m) r

theorem disc_iff {x : Space m} {r : ℝ} (hr : 0 < r) :
    x ∈ disc m r ↔ ∀ i, ‖x i‖ < r := by
  rw [disc,mem_ball,dist_zero_right]
  exact pi_norm_lt_iff (x := x) hr

theorem disc_connected (m : ℕ) (r : ℝ) : IsPreconnected (disc m r) :=
  (convex_ball _ _).isPreconnected

def box (L : Change n m) (r s : ℝ) := L ⁻¹' (disc m r ×ˢ disc (n-m) s)

theorem box_open (L : Change n m) (r s : ℝ) : IsOpen (box L r s) :=
  (isOpen_ball.prod isOpen_ball).preimage L.continuous

theorem box_mem (L : Change n m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ∈ box L r s := by
  rw [box,mem_preimage,map_zero]
  exact ⟨mem_ball_self hr,mem_ball_self hs⟩

theorem smaller_disc {D : Set (Space m)} (hD : D ∈ 𝓝 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r < δ ∧ disc m r ⊆ D := by
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ hs)
  exact ⟨r,hr,(lt_min_iff.mp hr').1,(ball_subset_ball (lt_min_iff.mp hr').2.le).trans he⟩

theorem box_control {E : Set (Space n)} (L : Change n m) (hE : E ∈ 𝓝 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ s < δ ∧ ∃ D ∈ 𝓝 (0 : Space m),
      ∀ r, disc m r ⊆ D → box L r s ⊆ E := by
  have h : L.symm ⁻¹' E ∈ 𝓝 ((0 : Space m), (0 : Space (n-m))) :=
    (linear_tendsto_zero L.symm) hE
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨s,hs,hδ',he⟩ := smaller_disc hV hδ
  refine ⟨s,hs,hδ',U,hU,fun _ hsub z hz ↦ ?_⟩
  have hz' : L.symm (L z) ∈ E := hUV ⟨hsub hz.1,he hz.2⟩
  rwa [L.symm_apply_apply] at hz'

end ANNS.ChapterIII.Parametrization
