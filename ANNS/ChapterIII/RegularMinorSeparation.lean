module

public import ANNS.ChapterIII.RegularMinorCoordinates

/-! # ANNS III.2.96. An arbitrary open set of projections separates the exterior power. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}

theorem separates (ho : IsOpen W) (hn : W.Nonempty) {v : Minor p n} (hv : v ≠ 0) :
    ∃ L ∈ W, onMinors L v ≠ 0 := by
  by_contra! h
  obtain ⟨L,hL⟩ := hn
  have ha : AnalyticOnNhd ℂ (fun M => onMinors M v) univ :=
    fun _ _ => onMinors_analytic _ _
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ L)
    ((ho.eventually_mem hL).mono fun _ hz => h _ hz)
  apply hv
  funext I
  exact (minor_select I v).symm.trans (he (mem_univ _))

def energy (v : Minor p n) := ∑ i, Complex.normSq (v i)

theorem energy_cont (p n : ℕ) : Continuous (energy (p := p) (n := n)) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem onMinors_cont (L : H n →L[ℂ] H p) : Continuous (onMinors L) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem onMinors_smul (L : H n →L[ℂ] H p) (v : Minor p n) (a : ℂ) :
    onMinors L (a • v) = a * onMinors L v := by
  simp only [onMinors,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem energy_smul (v : Minor p n) (a : ℂ) :
    energy (a • v) = Complex.normSq a * energy v := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]

theorem local_control (ho : IsOpen W) (hn : W.Nonempty)
    {v : Minor p n} (hv : v ≠ 0) :
    ∃ L ∈ W, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ u in 𝓝 v, energy u < c * Complex.normSq (onMinors L u) := by
  obtain ⟨L,hl,he⟩ := separates ho hn hv
  have hp := Complex.normSq_pos.mpr he
  obtain ⟨c,hc⟩ := exists_gt (max 0 (energy v / Complex.normSq (onMinors L v)))
  obtain ⟨hc,hc'⟩ := max_lt_iff.mp hc
  refine ⟨L,hl,c,hc,?_⟩
  exact (energy_cont p n).continuousAt.eventually_lt
    (continuousAt_const.mul (Complex.continuous_normSq.comp (onMinors_cont L)).continuousAt)
    ((div_lt_iff₀ hp).mp hc')

theorem cover_minors (ho : IsOpen W) (hn : W.Nonempty) {S : Set (Minor p n)}
    (hk : IsCompact S) (hs : ∀ v ∈ S, v ≠ 0) :
    ∃ F : Finset (H n →L[ℂ] H p), (∀ L ∈ F, L ∈ W) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v ∈ S, ∃ L ∈ F, energy v < c * Complex.normSq (onMinors L v) := by
  let P := fun A : Set (Minor p n) =>
    ∃ F : Finset (H n →L[ℂ] H p), (∀ L ∈ F, L ∈ W) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v ∈ A, ∃ L ∈ F, energy v < c * Complex.normSq (onMinors L v)
  refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨∅,by simp,1,one_pos,by simp⟩
  · rintro _ _ hi ⟨F,hF,c,hc,h⟩
    exact ⟨F,hF,c,hc,fun _ hz => h _ (hi hz)⟩
  · rintro _ _ ⟨F,hF,c,hc,h⟩ ⟨G,hG,d,_,h'⟩
    refine ⟨F ∪ G,?_,max c d,hc.trans_le (le_max_left _ _),?_⟩
    · intro L hl
      exact (Finset.mem_union.mp hl).elim (hF L) (hG L)
    rintro v (hv|hv)
    · obtain ⟨L,hl,he⟩ := h v hv
      exact ⟨L,Finset.mem_union_left _ hl,he.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Complex.normSq_nonneg _))⟩
    obtain ⟨L,hl,he⟩ := h' v hv
    exact ⟨L,Finset.mem_union_right _ hl,he.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Complex.normSq_nonneg _))⟩
  intro v hv
  obtain ⟨L,hl,c,hc,he⟩ := local_control ho hn (hs v hv)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds he,{L},by simpa using hl,c,hc,
    fun _ h => ⟨L,Finset.mem_singleton_self L,h⟩⟩

end ANNS.ChapterIII.RegularIntegration
