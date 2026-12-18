module

public import ANNS.ChapterIII.PeriodicLogDescent
public import ANNS.ChapterIII.PluriharmonicPull
public import ANNS.ChapterIII.PureImaginaryDerivative

/-! # ANNS III.2.79. The holomorphic and antiholomorphic summands have opposite constant jumps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

theorem exp_pull (hf : On domain f) : Splits univ (f ∘ exp) :=
  (hf.pull open_domain (W := univ) (F := exp) (fun _ _ ↦ analyticAt_id.cexp)
    (fun z _ ↦ exp_ne_zero z)).splits isOpen_univ convex_univ

def jump (g : ℂ → ℂ) (z : ℂ) := g (z + τ) - g z

theorem jumps_opposite (he : EqOn (f ∘ exp) (g+h) univ) (z : ℂ) :
    jump g z = -jump h z := by
  have ha := he (mem_univ (z+τ))
  change f (exp (z + τ)) = _ at ha
  rw [exp_periodic z] at ha
  have hb := he (mem_univ z)
  have k : g (z+τ) + h (z+τ) = g z + h z := ha.symm.trans hb
  unfold jump
  linear_combination k

theorem jump_constant (hg : AnalyticOnNhd ℂ g univ) (hh : ∀ z, AntiAt h z)
    (he : EqOn (f ∘ exp) (g+h) univ) (z : ℂ) : jump g z = jump g 0 := by
  have ha : AnalyticOnNhd ℂ (jump g) univ := by
    intro x _
    have hp : AnalyticAt ℂ (fun z ↦ z + τ) x := analyticAt_id.add analyticAt_const
    have hq : AnalyticAt ℂ (g ∘ (fun z ↦ z + τ)) x := (hg _ (mem_univ _)).comp hp
    exact hq.sub (hg x (mem_univ x))
  have hb (x : ℂ) : AntiAt (jump g) x := by
    have ht : AntiAt (h - h ∘ (fun z ↦ z + τ)) x :=
      (hh x).sub (AntiAt.comp (F := fun z ↦ z + τ) (b := x) (hh _) (analyticAt_id.add analyticAt_const))
    apply ht.congr
    filter_upwards with y
    rw [jumps_opposite he y,jump,neg_sub]
    rfl
  exact constant_both isOpen_univ isPreconnected_univ ha (fun x _ ↦ hb x)
    (mem_univ z) (mem_univ 0)

theorem remove_jump (hg : AnalyticOnNhd ℂ g univ) (hh : ∀ z, AntiAt h z)
    (he : EqOn (f ∘ exp) (g+h) univ) :
    ∃ a : ℂ, Function.Periodic (fun z ↦ g z - a*z) τ ∧
      Function.Periodic (fun z ↦ h z - a*conj z) τ := by
  let a := jump g 0 / τ
  have hc (z) : g (z+τ) - g z = a*τ :=
    (jump_constant hg hh he z).trans (div_mul_cancel₀ _ τ_ne_zero).symm
  refine ⟨a,fun z ↦ ?_,fun z ↦ ?_⟩
  · dsimp only
    linear_combination hc z
  dsimp only
  rw [map_add,conj_τ]
  have h' := (jumps_opposite he z).symm.trans (hc z)
  unfold jump at h'
  linear_combination -h'

end ANNS.ChapterIII.Pluriharmonic.Punctured
