module

public import ANNS.ChapterIII.PolydiscBox

/-! # ANNS III.2.43. The representative given by the original set in an arbitrarily small box -/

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
variable {A Y : Set (Space n)} {L : Change n m}

theorem small_box (h : Dominant (project L) Y 0)
    (he : ∀ᶠ z in 𝓝 0, z ∈ A ↔ z ∈ Y) {D : Set (Space m)} (hD : D ∈ 𝓝 0)
    {E : Set (Space n)} (hE : E ∈ 𝓝 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r s, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ E ∧ disc m r ⊆ D ∧
      A ∩ box L r s = overSet (project L) Y (disc m r) := by
  let G := {z | z ∈ A ↔ z ∈ Y}
  obtain ⟨s,hs,hδ',U,hu,hb⟩ := box_control L (E := E ∩ G) (inter_mem hE he) hδ
  have hw : ∀ᶠ z in 𝓝 (0 : Space n), (L z).2 ∈ disc (n-m) s :=
    (continuous_snd.comp L.continuous).continuousAt.eventually (isOpen_ball.eventually_mem
      (show (L 0).2 ∈ disc (n-m) s by rw [map_zero]; exact mem_ball_self hs))
  obtain ⟨r,hr,hδr,hr'⟩ := smaller_disc (inter_mem (inter_mem hu hD) (h.small hw)) hδ
  have he' := hb r (fun _ hz ↦ (hr' hz).1.1)
  refine ⟨r,s,hr,hδr,hs,hδ',fun _ hz ↦ (he' hz).1,fun _ hz ↦ (hr' hz).1.2,?_⟩
  ext z
  constructor
  · exact fun hz ↦ ⟨(he' hz.2).2.mp hz.1,hz.2.1⟩
  intro hz
  have hbox : z ∈ box L r s := ⟨hz.2,(hr' hz.2).2 z ⟨hz.1,rfl⟩⟩
  exact ⟨(he' hbox).2.mpr hz.1,hbox⟩

theorem in_boxes {c : Fin (k+1) → Space m → ℂ} {d : Space m → ℂ}
    {t : Space n → ℂ} {J : Space m × ℂ → Space n}
    (C : Oka.Third.Chart (project L) Y 0 t c d J) (hp : (ideal Y 0).IsPrime)
    (he : ∀ᶠ z in 𝓝 0, z ∈ A ↔ z ∈ Y) {E : Set (Space n)} (hE : E ∈ 𝓝 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r s q, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ E ∧
      A ∩ box L r s = overSet (project L) Y (disc m r) ∧
      Parametrized (project L) (A ∩ box L r s) (disc m r) d q := by
  obtain ⟨D,hD,hP⟩ := projection_basis C hp
  obtain ⟨r,s,hr,hδr,hs,hδs,hb,hu,hg⟩ := small_box C.dom he hD hE hδ
  obtain ⟨q,hq⟩ := parametrize C hp (hP _ hu isOpen_ball) (disc_connected _ _) (mem_ball_self hr)
  exact ⟨r,s,q,hr,hδr,hs,hδs,hb,hg,hg.symm ▸ hq⟩

end ANNS.ChapterIII.Parametrization
