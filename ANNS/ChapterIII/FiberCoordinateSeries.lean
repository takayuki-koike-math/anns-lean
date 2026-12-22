module

public import ANNS.ChapterIII.FiberPeriodicCoefficients
public import ANNS.ChapterIII.FiberPeriodicPrimitive

/-! # ANNS III.2.209 (246). The series of any continuous coordinate of the periodic coefficients converges on the entire original radial domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (S : IsComplexSpace B.object) {i j : I} {m : ℕ}
variable (r : Radial A) (q : Radial D)
variable (f : Cocycle B a A F₁) (t : Normalized a m)
variable {R : ℝ}
variable (d : Scalar.cycles B S U →ₗ[ℂ] ℂ)
variable (c : let _ := Scalar.cycleTopology B S U; Continuous d)

include c in
theorem coordinate_bound (hR : Radius A R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, ‖d (selected S r f t n)‖ ≤ M * R^(-n) := by
  obtain ⟨M,hM,p⟩ := Scalar.bounded_functional B S _ (scaled_bound S r f t hR) d c
  refine ⟨M,hM,fun n => ?_⟩
  specialize p n
  change ‖d ((R:ℂ)^n • selected S r f t n)‖ ≤ M at p
  rw [map_smul,smul_eq_mul,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hR.1] at p
  rw [zpow_neg,← div_eq_mul_inv,le_div_iff₀ (zpow_pos hR.1 _),mul_comm]
  exact p

include c in
theorem coordinate_series [CompactSpace X] [T2Space X] [Nonempty X] (hu : iSup U = ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g A ∧ ∀ w ∈ A,
      HasSum (fun n : ℤ => d (selected S r f t n) * w^n) (g w) := by
  obtain ⟨Q⟩ := shrink hu
  let b : ℤ → I → X → ℂ := fun n _ _ => d (selected S r f t n)
  have v : Q.Controlled A (fun _ => 1) b := by
    intro R hR
    obtain ⟨C,hC,L⟩ := coordinate_bound S r f t d c hR
    exact ⟨C,hC,fun n _ _ _ => by rw [one_mul]; exact L n⟩
  have hb : ∀ n, Hol B U (b n) := fun _ _ _ _ => analyticAt_const
  have hz : 0 ∈ A → ∀ n : ℕ, b (.negSucc n) = 0 := by
    intro h n
    funext i x
    exact (congrArg d (selected_negative S r f t h (show Int.negSucc n < 0 by omega))).trans
      (map_zero _)
  have p : Inside A A (Rate.alpha (fun _ => 1)) := by
    rw [constant_rate.2]
    exact Inside.full r
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,W,hx,_,g,hg,k⟩ := (v.somePatch constant_rate.1 p hb r hz) x
  exact ⟨g x,hg.fiber hx,k x hx⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
