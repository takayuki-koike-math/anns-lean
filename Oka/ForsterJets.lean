module

public import Oka.ForsterAssemble

/-! Open mapping iterated along powers of the maximal ideal controls jets into any target ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cut Cut.Charts
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

variable {R : Type} [CommRing R] {m : Ideal R} {c : ℂ →+* R}
variable [Context A] {x : U} {v : I → Coeff A.R U}

theorem jets (a : Atlas A) (h : PointGenerators x v) (φ : Coeff A.R U →+* R)
    (hc : ∀ z, φ (const a U z) = c z) (hm : ∀ i, φ (v i) ∈ m)
    (k : ℕ) (s : ℕ → Coeff A.R U) (hs : Tendsto s atTop (𝓝 0)) :
    Cut.Approx c (m ^ k) (fun n => φ (s n)) := by
  induction k generalizing s with
  | zero => exact Cut.Approx.of_mem fun _ => by simp
  | succ k ih =>
    let _ : IsIsometricVAdd (Coeff A.R U) (Coeff A.R U) := (scalars A U).iso
    obtain ⟨u,hz,hu⟩ := Series.lift_null (assemble a v) (onto a h) (cont a v) hs
    have he (n : ℕ) : φ (s n) = c (u n).1 + ∑ i, φ ((u n).2 i) * φ (v i) := by
      rw [← hu n]
      change φ (const a U (u n).1 + ∑ i, (u n).2 i * v i) = _
      rw [map_add,map_sum,hc]
      simp only [map_mul]
    simp only [he]
    refine (Cut.Approx.basic _ ((continuous_fst.tendsto _).comp hz)).add (Cut.Approx.sum
      (z := fun i n => φ ((u n).2 i) * φ (v i)) ?_)
    intro i
    exact (ih _ (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hz) i)).map
      (LinearMap.toSpanSingleton _ _ (φ (v i))) (by
        intro b hb
        rw [pow_succ]
        exact Ideal.mul_mem_mul hb (hm i))
end Oka.Grauert.Forster
