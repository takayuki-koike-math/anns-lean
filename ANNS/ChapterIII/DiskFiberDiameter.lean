module

public import ANNS.ChapterIII.DiskTraceSheets

/-! # ANNS III.2.88. The logarithm of the squared diameter of an unramified fibre. -/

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
open Poles
theorem psh_log_sum {ι : Type} [Fintype ι] (ho : IsOpen U)
    (F : ι → H n → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    Psh U (fun z => potential (fun i => F i z)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact (bottom U).congr ho fun _ _ => (pole.mpr fun i => isEmptyElim i).symm
  | inr h => exact log_sum_psh ho F hf

namespace Piece
variable {P : Piece n} {y : P.Base}

/-- Each extremum is over a finite set, including when the diameter is zero. -/
def spread (P : Piece n) (w : P.Base) : WithBot ℝ :=
  (P.nodes w).sup fun a => (P.nodes w).sup fun b => potential (a - b)

theorem spread_le {r : WithBot ℝ} (hy : y ∈ P.D) :
    P.spread y ≤ r ↔ ∀ a ∈ P.fiber y, ∀ b ∈ P.fiber y, potential (a - b) ≤ r := by
  simp only [spread,Finset.sup_le_iff,mem_nodes hy]

theorem le_spread (hy : y ∈ P.D) {a b : H n} (ha : a ∈ P.fiber y) (hb : b ∈ P.fiber y) :
    potential (a - b) ≤ P.spread y :=
  (spread_le hy).mp le_rfl a ha b hb

theorem spread_eq (hy : y ∈ P.regular) {s : Fin P.q → H n}
    (hs : Injective s) (hm : ∀ i, s i ∈ P.fiber y) :
    P.spread y = Finset.univ.sup fun i => Finset.univ.sup fun j => potential (s i - s j) := by
  apply le_antisymm
  · rw [spread_le hy.1,← listing hy hs hm]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun k => potential (s i - s k)) (Finset.mem_univ j))
  simp only [Finset.sup_le_iff,Finset.mem_univ,forall_true_left]
  exact fun i j => le_spread hy.1 (hm i) (hm j)

theorem spread_psh (P : Piece n) : Psh P.regular P.spread := by
  apply locality
  intro y hy
  obtain ⟨s,hs,he⟩ := sections hy
  obtain ⟨V,hv,ho,hw⟩ := _root_.mem_nhds_iff.mp
    (he.and (eventually_all.mpr fun i => (hs i).eventually_analyticAt))
  let g : Fin P.q → Fin P.q → P.Base → WithBot ℝ :=
    fun i j z => potential (s i z - s j z)
  have hg (i j : Fin P.q) : Psh V (g i j) := by
    apply psh_log_sum ho (fun k z => (s i z - s j z) k)
    exact fun k z hz => (analyticAt_pi_iff (f := fun k z => (s i z - s j z) k)).mp
      (((hv hz).2 i).sub ((hv hz).2 j)) k
  refine ⟨V,ho,hw,(finite_max Finset.univ
    (F := fun i => Finset.univ.sup (g i)) ho
    (fun i _ => finite_max _ ho fun j _ => hg i j)).congr ho ?_⟩
  intro z hz
  obtain ⟨hr,hi,hm⟩ := (hv hz).1
  simp only [Finset.sup_apply]
  exact (spread_eq hr hi hm).symm

theorem sq_continuous (n : ℕ) :
    Continuous (fun w : H n × H n => sumSq (w.1 - w.2)) := by
  unfold sumSq
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
    (continuous_fst.sub continuous_snd)).norm.pow _

theorem spread_small (hx : P.Single x) (c : ℝ) :
    ∀ᶠ w in 𝓝 (P.π x), w ∈ P.regular → P.spread w ≤ c := by
  have h : ∀ᶠ z in 𝓝 (x,x), sumSq (z.1 - z.2) < Real.exp c :=
    (sq_continuous n).continuousAt.eventually
      (gt_mem_nhds (by simp [sumSq,Real.exp_pos]))
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [hx.small (eventually_mem_set.mpr hA),hx.small (eventually_mem_set.mpr hB)]
    with w hw hw' hr
  exact (spread_le hr.1).mpr fun a ha b hb => (potential_lt.mpr
    (hAB (show (a,b) ∈ A ×ˢ B from ⟨hw a ha,hw' b hb⟩))).le

end Piece

end ANNS.ChapterIII.DiskExtension

