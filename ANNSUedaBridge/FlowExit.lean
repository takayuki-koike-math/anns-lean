module

public import ANNSUedaBridge.FlowEstimate

/-! # ANNS V.3.6. First exit after a logarithmic change of the time variable. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

def time (n : ℕ) (z : ℂ) : ℝ := n*S.τ.im + z.im

/-- The strictly superharmonic correction in w makes a minimizing
failed passage yield an analytic disc that is strictly inside off its center. -/
def score (L : ℝ) (n : ℕ) (z w : ℂ) : ℝ :=
  S.time n z + L * log ‖w‖ - ‖w‖^2

structure Exit (U : Set S.Surface) (R : ℝ) (n : ℕ) (z w : ℂ) : Prop where
  row : S.Row z
  ne : w ≠ 0
  bound : ‖w‖ ≤ R
  fails : ¬ S.Pass U n z w

def First (U : Set S.Surface) (R L : ℝ) (n : ℕ) (z w : ℂ) : Prop :=
  ∀ ⦃m y v⦄, S.Exit U R m y v → S.score L n z w ≤ S.score L m y v

theorem pass_open (ho : IsOpen U) :
    IsOpen {p : ℕ × ℂ × ℂ | p.2.1 ∈ S.strip ∧ S.Pass U p.1 p.2.1 p.2.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨n,z,w⟩ ⟨hz,hp⟩
  have ht : ∀ᶠ p : ℕ × ℂ × ℂ in 𝓝 (n,z,w), p.1 = n :=
    continuous_fst.continuousAt.eventually ((isOpen_discrete ({n} : Set ℕ)).mem_nhds (mem_singleton n))
  filter_upwards [ht,continuous_snd.continuousAt.eventually (hp.near ho hz),
    (continuous_fst.comp continuous_snd).continuousAt.eventually (S.open_strip.mem_nhds hz)]
    with p he hk hq
  exact ⟨hq,he.symm ▸ hk⟩

theorem score_cont (L : ℝ) (p : ℕ × ℂ × ℂ) (hp : p.2.2 ≠ 0) :
    ContinuousAt (fun q : ℕ × ℂ × ℂ => S.score L q.1 q.2.1 q.2.2) p := by
  have hf : Continuous (fun q : ℕ × ℂ × ℂ => (q.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := fun k : ℕ => (k : ℝ))).comp continuous_fst
  have hl : ContinuousAt (fun q : ℕ × ℂ × ℂ => log ‖q.2.2‖) p :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.log (norm_ne_zero_iff.mpr hp)
  unfold score time
  fun_prop

variable {S}
theorem Exit.period (h : S.Exit U R n z w) (L : ℝ) :
    ∃ y ∈ Horizontal.rect 0 S.τ.im, S.Exit U R n y w ∧ S.score L n y w = S.score L n z w := by
  obtain ⟨y,hy,he,hq⟩ := S.period_point h.row
  refine ⟨y,hy,⟨hy.2,h.ne,h.bound,fun hp => h.fails ⟨hp.1,?_⟩⟩,by rw [score,score,time,time,he]⟩
  rw [← hq _ (hp.1 n le_rfl)]
  exact hp.2

end Data

end
end ANNS.ChapterIV.Suspension
