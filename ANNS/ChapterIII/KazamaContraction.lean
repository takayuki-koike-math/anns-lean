module

public import ANNS.ChapterIII.KazamaProjections

/-! # ANNS III.2.199. Geometric bounds uniform in the rotated fibre variable -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

def Circular (U : Opens ℂ) : Prop := ∀ {v : ℂ}, ‖v‖ = 1 → stable v U

theorem circular_star : Circular starPlane :=
  fun h => stable_star (nonzero h)

theorem circular_disc (b : Bool) (r : ℝ) : Circular (disc b r) :=
  fun h => stable_disc h b r

theorem Circular.pow (h : Circular U) (hu : ‖u‖ = 1) (hw : w ∈ U) (n : ℕ) : u^n*w ∈ U :=
  h (by rw [norm_pow,hu,one_pow]) w hw

def circ (K : Set ℂ) : Set ℂ :=
  (fun x : ℂ × ℂ => x.1*x.2) '' (sphere (0:ℂ) 1 ×ˢ K)

theorem circ_compact {K : Set ℂ} (hk : IsCompact K) : IsCompact (circ K) :=
  ((isCompact_sphere _ _).prod hk).image (continuous_fst.mul continuous_snd)

theorem circ_sub {K : Set ℂ} (h : Circular U) (k : K ⊆ U) : circ K ⊆ U := by
  rintro _ ⟨x,⟨s,t⟩,rfl⟩
  exact h (mem_sphere_zero_iff_norm.mp s) _ (k t)

theorem circ_mem {K : Set ℂ} (hw : w ∈ K) (hu : ‖u‖ = 1) (n : ℕ) : u^n*w ∈ circ K :=
  ⟨(u^n,w),⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_pow,hu,one_pow]),hw⟩,rfl⟩

def ZeroPart (U : Opens ℂ) (R : ℝ) (F : ℂ × ℂ → ℂ) : Prop :=
  Inside U R F ∧ ∀ w ∈ U,F (0,w) = 0

theorem linear_bound {K : Set ℂ} (hk : IsCompact K) (k : K ⊆ U)
    (hf : ZeroPart U R F) (ht : 0 < t) (h : t < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0:ℂ) t, ∀ w ∈ K, ‖F (z,w)‖ ≤ C * ‖z‖ := by
  have b : closedBall (0:ℂ) t ×ˢ K ⊆ ball (0:ℂ) R ×ˢ (U : Set ℂ) :=
    Set.prod_mono (closedBall_subset_ball h) k
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ t).prod hk).exists_bound_of_continuousOn
    (hf.1.fderiv.continuousOn.mono b)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz w hw
  have l : closedBall (0:ℂ) t ×ˢ {w} ⊆ closedBall (0:ℂ) t ×ˢ K :=
    Set.prod_mono Subset.rfl (singleton_subset_iff.mpr hw)
  have j := ((convex_closedBall (0:ℂ) t).prod (convex_singleton w)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hf.1 x (b (l hx))).differentiableAt)
    (fun x hx => (hC x (l hx)).trans (le_max_left C 0))
    (x:=(0,w)) (y:=(z,w)) ⟨mem_closedBall_self ht.le,rfl⟩ ⟨hz,rfl⟩
  simpa only [hf.2 w (k hw),sub_zero,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,
    norm_zero,max_eq_left (norm_nonneg z)] using j

def step (a u : ℂ) (F : ℂ × ℂ → ℂ) (n : ℕ) (x : ℂ × ℂ) := F (a^n*x.1,u^n*x.2)

theorem contracted (ha : ‖a‖ < 1) (n : ℕ) (z : ℂ) : ‖a^n*z‖ ≤ ‖z‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha.le)

theorem geometric {K : Set ℂ} (hk : IsCompact K) (k : K ⊆ U) (c : Circular U)
    (ha : ‖a‖ < 1) (hu : ‖u‖ = 1)
    (hf : ZeroPart U R F) (ht : 0 < t) (h : t < R) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n,∀ z ∈ ball (0:ℂ) t,∀ w ∈ K,‖step a u F n (z,w)‖ ≤ b n := by
  obtain ⟨C,hC,j⟩ := linear_bound (circ_compact hk) (circ_sub c k) hf ht h
  refine ⟨fun n => C * (‖a‖^n * t),((summable_geometric_of_lt_one (norm_nonneg _) ha).mul_right t).mul_left C,?_⟩
  intro n z hz w hw
  have hz' := mem_ball_zero_iff.mp hz
  apply (j _ (mem_closedBall_zero_iff.mpr ((contracted ha n z).trans hz'.le)) _
    (circ_mem hw hu n)).trans
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz'.le (by positivity)) hC

end ANNS.ChapterIII.Kazama.Suspension

