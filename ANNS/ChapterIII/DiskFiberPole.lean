module

public import ANNS.ChapterIII.DiskTraceDeficit
public import ANNS.ChapterIII.DiskFiberDiameter

/-! # ANNS III.2.88. A local pole exactly on the locus of one-point fibres. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
open Atlas.Removal
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}

theorem analytic_pole (ha : AnalyticSetAt Z x) :
    ∃ f : H n → WithBot ℝ, PS f x ∧ ∀ᶠ z in 𝓝 x, f z = ⊥ ↔ z ∈ Z := by
  obtain ⟨k,F,hF,he⟩ := ha
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (eventually_all.mpr fun i => (hF i).eventually_analyticAt)
  refine ⟨_,⟨U,ho,hx,psh_log_sum ho F (fun i _ h => hU h i)⟩,?_⟩
  exact he.mono fun _ h => pole.trans h.symm

namespace Piece

variable {P : Piece n} {y : P.Base}

def dispersion (P : Piece n) : H n → WithBot ℝ :=
  fill P.regular P.spread ∘ P.π

theorem Single.dispersion_ps (hx : P.Single x) : PS P.dispersion x :=
  (fill_psh P.regular_open P.spread_psh (P.data.analytic _ hx.base)
    ((P.dense _ hx.base).mono fun _ h => h.2)
    ((P.data.base.eventually_mem hx.base).mono fun _ h hn => ⟨h,hn⟩)
    (spread_small hx 0)).pull hx.projection

theorem Single.dispersion_bot (hx : P.Single x) : P.dispersion x = ⊥ := by
  by_contra hn
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hn
  have h : P.dispersion x ≤ ((a - 1 : ℝ) : WithBot ℝ) := fill_le (spread_small hx _)
  exact (sub_one_lt a).not_ge (WithBot.coe_le_coe.mp (ha.le.trans h))

theorem large_spread (hy : y ∈ P.D) {z w : H n} (hz : z ∈ P.fiber y)
    (hw : w ∈ P.fiber y) (hn : z ≠ w) :
    ∃ b : ℝ, ∀ᶠ a in 𝓝 y, a ∈ P.regular → (b : WithBot ℝ) ≤ P.spread a := by
  have h : sumSq (z - w) ≠ 0 := fun he => hn (sub_eq_zero.mp (funext (sumSq_zero.mp he)))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_of_le_of_ne (sumSq_nonneg _) (Ne.symm h))
  have hh : ∀ᶠ v in 𝓝 (z,w), r < sumSq (v.1 - v.2) :=
    (sq_continuous n).continuousAt.eventually (lt_mem_nhds hr')
  rw [nhds_prod_eq] at hh
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hh
  have ha := P.data.lifts y hy z hz (eventually_mem_set.mpr hA)
  have hb := P.data.lifts y hy w hw (eventually_mem_set.mpr hB)
  rw [hz.2] at ha
  rw [hw.2] at hb
  refine ⟨Real.log r,?_⟩
  filter_upwards [ha,hb] with a ha' hb' he
  obtain ⟨s,hs,hs'⟩ := ha'
  obtain ⟨t,ht,ht'⟩ := hb'
  apply le_trans _ (le_spread he.1 hs ht)
  apply le_of_not_gt
  rw [potential_lt,Real.exp_log hr]
  exact (show r < sumSq (s-t) from hAB (show (s,t) ∈ A ×ˢ B from ⟨hs',ht'⟩)).not_gt

theorem dispersion_finite (hz : x ∈ P.Z) (hy : P.π x ∈ P.D) (hn : ¬ P.Single x)
    (hb : ∀ᶠ w in 𝓝 (P.π x), w ∈ P.regular → P.spread w ≤ c) :
    P.dispersion x ≠ ⊥ := by
  have h : ∃ z ∈ P.fiber (P.π x), z ≠ x := by
    by_contra! hh
    exact hn ⟨hz,hy,hh⟩
  obtain ⟨z,hz',hne⟩ := h
  obtain ⟨b,hb'⟩ := large_spread hy hz' ⟨hz,rfl⟩ hne
  apply ne_bot_of_gt
  refine (WithBot.bot_lt_coe b).trans_le (fill_lower hb ?_)
  intro r hr
  obtain ⟨w,hw,h1,h2⟩ := ((P.dense _ hy).and_eventually (hb'.and hr)).exists
  exact (h1 hw).trans (h2 hw)

theorem Single.pole (hx : P.Single x) :
    ∃ f : H n → WithBot ℝ, PS f x ∧ ∀ᶠ z in 𝓝 x, f z = ⊥ ↔ P.Single z := by
  obtain ⟨g,hg,he⟩ := analytic_pole hx.analytic
  refine ⟨P.dispersion ⊔ g,hx.dispersion_ps.max hg,?_⟩
  have h := hx.projection.continuousAt.eventually ((P.data.base.eventually_mem hx.base).and
    (spread_small hx 0).eventually_nhds)
  filter_upwards [h,he] with z hz hz'
  rw [Pi.sup_apply,sup_eq_bot_iff,hz']
  exact ⟨fun e => by_contra fun hn => dispersion_finite e.2 hz.1 hn hz.2 e.1,
    fun hs => ⟨hs.dispersion_bot,hs.mem⟩⟩

end Piece

end ANNS.ChapterIII.DiskExtension
