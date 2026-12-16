module

public import Oka.CutEntire
public import Oka.Noetherian

/-! Control of finite jets through iterated open mapping, and closedness of ambient germ equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
namespace Entire
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {I : Type} [Fintype I] {p : V}

open scoped Charts


theorem approx (p : V) (k : ℕ) (x : ℕ → E V) (hx : Tendsto x atTop (𝓝 0)) :
    Approx (constGerm V) (maximal V ^ k) (fun n => germ p (x n)) := by
  induction k generalizing x with
  | zero => exact Approx.of_mem fun _ => by simp
  | succ k ih =>
    let J := Fin (Module.finrank ℂ V)
    let e : V ≃L[ℂ] (J → ℂ) := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
    let _ : IsIsometricVAdd (E V) (E V) := (hol (Poly.smooth (domain V)) ⊤).iso
    obtain ⟨u,hz,hu⟩ := Series.lift_null (assemble e p) (surj e p) (cont e p) hx
    have he (n : ℕ) : germ p (x n) = constGerm V (u n).1 +
        ∑ i, germ p ((u n).2 i) * germ p (z e p i) := by
      rw [← hu n]
      change germ p (constant (u n).1 + ∑ i, (u n).2 i * z e p i) = _
      rw [map_add,map_sum]
      simp only [map_mul]
      rfl
    simp only [he]
    refine (Approx.basic _ ((continuous_fst.tendsto _).comp hz)).add (Approx.sum
      (z := fun i n => germ p ((u n).2 i) * germ p (z e p i)) ?_)
    intro i
    have hi : germ p (z e p i) ∈ maximal V := by
      change HolGerm.value (germAt (val (z e p i)) p (analytic _ _)) = 0
      rw [germAt_value]
      change Cartan.coord e p i p = 0
      simp [Cartan.coord]
    exact (ih _ (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hz) i)).map
      (LinearMap.toSpanSingleton _ _ (germ p (z e p i))) (by
        intro m hm
        rw [pow_succ]
        exact Ideal.mul_mem_mul hm hi)

theorem limit (p : V) (P : Submodule (HolGerm V) (I → HolGerm V))
    {a : I → E V} {x : I → ℕ → E V} (hx : ∀ i, Tendsto (x i) atTop (𝓝 0))
    (h : ∀ n, (fun i => germ p (a i - x i n)) ∈ P) :
    (fun i => germ p (a i)) ∈ P := by
  let _ := germ_local (V := V)
  let _ := HolGerm.noetherian V
  exact krull_rows (maximal V) maximal_ne_top P _ (fun n i => germ p (x i n))
    (fun k i => approx p k _ (hx i)) (by
      intro n
      have hn := h n
      simp only [map_sub] at hn
      exact hn)

end Entire

end Oka.Grauert.Cut
