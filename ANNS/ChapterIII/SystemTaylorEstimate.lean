module

public import ANNS.ChapterIII.LogSystemBounds

/-! # ANNS III.2.104. Joint Taylor estimate and a direction attaining the logarithmic order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → E → ℂ} {p : κ → E → ℂ}

theorem system_bound (hg : ∀ i,AnalyticAt ℂ (g i) x)
    (hk : ∀ i,(k:ℕ∞) ≤ pointOrder (Oka.germAt (g i) x (hg i))) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ y in 𝓝 x, sumSq (fun i ↦ g i y) ≤ C * (‖y-x‖^2)^k := by
  choose A _ ha using fun i ↦ taylor_bound (hg i) (hk i)
  have hn : 0 ≤ ∑ i,A i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨(∑ i,A i^2) + 1,by linarith,?_⟩
  filter_upwards [eventually_all.mpr ha] with y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity : 0 ≤ (‖y-x‖^2)^k))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  refine (pow_le_pow_left₀ (norm_nonneg _) (hy i) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm k]

theorem system_rate (hg : ∀ i,AnalyticAt ℂ (g i) x)
    (hk : ∀ i,(k:ℕ∞) ≤ pointOrder (Oka.germAt (g i) x (hg i))) :
    Rate (system g) x (k:ℝ) := by
  obtain ⟨C,hC,hs⟩ := system_bound hg hk
  exact growth_rate hC (fun _ _ h ↦ potential_le h) hs

variable [Nontrivial E]

theorem system_line (hg : ∀ i,AnalyticAt ℂ (g i) x)
    (hk : ∀ i,(k:ℕ∞) ≤ pointOrder (Oka.germAt (g i) x (hg i)))
    {j : ι} (hj : pointOrder (Oka.germAt (g j) x (hg j)) = k) :
    ∃ v : E,v ≠ 0 ∧ ∃ L U : ℝ,∀ᶠ t in 𝓝[≠] (0:ℂ),
      (↑((k:ℝ)*logSqDist 0 t + L) : WithBot ℝ) ≤ system g (line x v t) ∧
      system g (line x v t) ≤ (↑((k:ℝ)*logSqDist 0 t + U) : WithBot ℝ) := by
  obtain ⟨v,hv,L,hl⟩ := direction_lower (hg j) hj
  obtain ⟨U,hu⟩ := (system_rate hg hk).line hv
  refine ⟨v,hv,L,U,?_⟩
  filter_upwards [hl,hu] with t ht ht'
  exact ⟨ht.trans (single_le_potential (fun i ↦ g i (line x v t)) j),ht'⟩

theorem system_greatest (hg : ∀ i,AnalyticAt ℂ (g i) x)
    (hk : ∀ i,(k:ℕ∞) ≤ pointOrder (Oka.germAt (g i) x (hg i)))
    {j : ι} (hj : pointOrder (Oka.germAt (g j) x (hg j)) = k) :
    IsGreatest (rates (system g) x) (k:ℝ) := by
  refine ⟨⟨by positivity,system_rate hg hk⟩,?_⟩
  rintro c ⟨_,hc⟩
  by_contra! hlt
  obtain ⟨v,hv,L,_,hl⟩ := system_line hg hk hj
  obtain ⟨t,ht,h'⟩ := (hl.and ((hc.line hv).strict hlt L)).exists
  exact ht.1.not_gt h'

theorem system_number (hg : ∀ i,AnalyticAt ℂ (g i) x)
    (hn : ∃ i,Oka.germAt (g i) x (hg i) ≠ 0) :
    number (system g) x = ((⨅ i,pointOrder (Oka.germAt (g i) x (hg i))).toNat : ℝ) := by
  let := noetherian E
  let w := fun i ↦ pointOrder (Oka.germAt (g i) x (hg i))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,he,j,hj⟩ := min_order (w := w) ⟨i,mt pointOrder_eq_top.mp hi⟩
  change _ = ((⨅ i,w i).toNat : ℝ)
  rw [he,ENat.toNat_natCast]
  exact (system_greatest hg (fun l ↦ he.ge.trans (iInf_le w l)) hj).csSup_eq

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
