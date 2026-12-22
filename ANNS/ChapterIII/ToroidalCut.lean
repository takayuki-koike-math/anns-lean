module

public import ANNS.ChapterIII.ToroidalNormalForm
public import ANNS.ChapterIII.KazamaCechZero

/-! # ANNS III.2.202. Restriction to two fundamental annuli and the rotation obstruction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

open ANNS.AnnularCauchy Oka.Cauchy
variable {s t : ℝ}


theorem restrict_band (h : AnalyticOnNhd ℂ f Ω) (p : 0 < s) :
    Regular starPlane s t f :=
  h.mono fun _ hz => ⟨from_annulus p hz.1,hz.2⟩

def cut (h : AnalyticOnNhd ℂ f Ω) : E0 A starPlane :=
  (put (restrict_band h A.pos),put (restrict_band h A.mpos))

theorem read_left (h : AnalyticOnNhd ℂ f Ω) (hx : x.1 ∈ annulus A.l A.M) (hw : x.2 ≠ 0) :
    rep (cut A h).1 x = f x := (read_eq (cut A h).1 ⟨x,hx,hw⟩).symm

theorem read_right (h : AnalyticOnNhd ℂ f Ω) (hx : x.1 ∈ annulus A.m A.top) (hw : x.2 ≠ 0) :
    rep (cut A h).2 x = f x := (read_eq (cut A h).2 ⟨x,hx,hw⟩).symm

theorem cut_formula (h : AnalyticOnNhd ℂ f Ω) (b : Kazama.Space starPlane)
    (e : ∀ x ∈ Ω,f (twist a u x) - f x = raw b x.2) :
    differential A (circular_star hu) (cut A h) = seamOnly A b := by
  apply Prod.ext
  · apply band_ext
    rintro ⟨x,hx,hw⟩
    rw [middle_apply]
    change rep (cut A h).2 x - rep (cut A h).1 x = 0
    rw [read_right A h ⟨hx.1,hx.2.trans A.max_lt_top⟩ hw,
      read_left A h ⟨A.lm.trans hx.1,hx.2⟩ hw,sub_self]
  apply band_ext
  rintro ⟨x,hx,hw⟩
  rw [seam_apply]
  change rep (cut A h).2 (twist a u x) - rep (cut A h).1 x = readBand (embed _ _ b) _
  rw [read_right (x:=twist a u x) A h (A.shift_seam hx) (circular_star hu _ hw),
    read_left A h ⟨hx.1,hx.2.trans A.below⟩ hw,read_embed,e x ⟨from_annulus A.pos hx,hw⟩]
  exact extend_eq _ hw

include A in
theorem remainder (b : Kazama.Space starPlane) (d : Reduced a u (fun x => raw b x.2)) :
    b - constants (mean b) ∈ (operator (circular_star hu)).range := by
  obtain ⟨F,c,hF,he⟩ := d
  have eq (x : E) (hx : x ∈ Ω) : F (twist a u x) - F x = raw (b - constants c) x.2 := by
    rw [raw,extend_eq _ (show x.2 ∈ starPlane from hx.2)]
    have h : raw b x.2 = _ := he x hx
    rw [raw,extend_eq _ (show x.2 ∈ starPlane from hx.2)] at h
    change _ = Kazama.values starPlane b ⟨x.2,hx.2⟩ - Kazama.values starPlane (constants c) ⟨x.2,hx.2⟩
    rw [constant_value]
    exact eq_sub_iff_add_eq.mpr h.symm
  let y := bandMean A.mpos A.second (cut A hF).2
  have e : operator (circular_star hu) y = b - constants c := by
    rw [← average_seam A (b - constants c),← cut_formula A hu hF _ eq,average_differential]
  have m := mean_diff (circular_star hu) y
  rw [e,map_sub,mean_constant,sub_eq_zero] at m
  exact ⟨y,by rw [m]; exact e⟩

end ANNS.ChapterIII.Kazama.Toroidal
