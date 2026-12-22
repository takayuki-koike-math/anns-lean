module

public import ANNS.ChapterIII.WeierstrassMoments
public import ANNS.ChapterIII.WeierstrassHankel

/-! # Simultaneous analytic tests for a branched projection and its sections

Test the full support with weight one and the complement of each
cut with the corresponding remainder polynomial, for real or complex
analytic parameter spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I V : Type} {n d : ℕ}

def cutValue (b : I → Fin d → V → ℂ) (i : I) (y : V) (z : ℂ) : ℂ :=
  ∑ j, b i j y * z ^ j.val

def testWeight (b : I → Fin d → V → ℂ) : Option I → V → ℂ → ℂ
  | none => fun _ _ => 1
  | some i => cutValue b i

def test (a : V → Fin n → ℂ) (b : I → Fin d → V → ℂ)
    (t : Option I × Fin (n+1)) (y : V) : ℂ :=
  (hankel (roots (a y)) (testWeight b t.1 y) t.2.val).det

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {y : V} {a : V → Fin n → ℂ} {b : I → Fin d → V → ℂ}

theorem analytic_det {k : ℕ} (M : V → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ i j, AnalyticAt 𝕜 (fun t => M t i j) y) :
    AnalyticAt 𝕜 (fun t => (M t).det) y := by
  let F (σ : Equiv.Perm (Fin k)) (j : Fin k) (t : V) := M t (σ j) j
  let G (σ : Equiv.Perm (Fin k)) (t : V) :=
    (Equiv.Perm.sign σ : ℤ) * (∏ j, F σ j) t
  have he : (fun t => (M t).det) = ∑ σ, G σ := by
    ext t
    simp only [Finset.sum_apply,G,Finset.prod_apply,F,Matrix.det_apply']
  rw [he]
  exact Finset.analyticAt_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_prod _ fun j _ => h _ _)

theorem analytic_weighted (ha : ∀ i, AnalyticAt 𝕜 (fun t => a t i) y)
    (hb : ∀ i j, AnalyticAt 𝕜 (b i j) y) (s : Option I) (m : ℕ) :
    AnalyticAt 𝕜 (fun t => ∑ u, testWeight b s t (roots (a t) u) *
      roots (a t) u ^ m) y := by
  cases s with
  | none =>
    simp only [testWeight,one_mul]
    exact analytic_moment ha m
  | some i =>
    let F (j : Fin d) (t : V) := b i j t * ∑ u, roots (a t) u ^ (j.val + m)
    have he : (fun t => ∑ u, testWeight b (some i) t (roots (a t) u) *
        roots (a t) u ^ m) = ∑ j, F j := by
      funext t
      simp only [testWeight,cutValue,Finset.sum_mul,Finset.sum_apply,F,Finset.mul_sum,
        pow_add,mul_assoc]
      exact Finset.sum_comm
    rw [he]
    exact Finset.analyticAt_sum _ fun j _ => (hb i j).mul (analytic_moment ha _)

theorem analytic_test (ha : ∀ i, AnalyticAt 𝕜 (fun t => a t i) y)
    (hb : ∀ i j, AnalyticAt 𝕜 (b i j) y) (s : Option I × Fin (n+1)) :
    AnalyticAt 𝕜 (test a b s) y := by
  apply analytic_det (fun t => hankel (roots (a t)) (testWeight b s.1 t) s.2.val)
  exact fun i j => analytic_weighted ha hb s.1 (i.val + j.val)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
