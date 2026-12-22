module

public import ANNS.ChapterIII.FiberRateComparison
public import ANNS.ChapterIII.FiberUedaBound

/-! # ANNS III.2.206. The intrinsic exponential rate on the torus, independent of the chosen Euclidean coordinates -/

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
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}

theorem rotation_rate {v : ℂ} (hv : ‖v‖ = 1) (k : Kazama.Nonresonant v) :
    0 < Rate.alpha (Kazama.delta v) ↔ Kazama.Bound v := by
  have h : Rate.Data (Kazama.delta v) := by
    constructor
    · exact fun n hn => norm_pos_iff.mpr (sub_ne_zero.mpr (k n hn).symm)
    refine ⟨2,by norm_num,fun n _ => (norm_sub_le _ _).trans ?_⟩
    rw [norm_one,norm_pow,hv,one_pow]
    norm_num
  exact h.positive_iff

variable [CompactSpace X] [T2Space X] (B : Atlas X)
variable (e : Class X ℝ ≃ₗ[ℝ] E) (hd : Larger e.toLinearMap d)

include hd B in
theorem distance_data (hn : ¬ IsOfFinAddOrder c) : Rate.Data (distances e.toLinearMap d c) :=
  ⟨distances_pos B e hd hn,⟨d,hd.pos,fun n _ => (distances_bound hd c n).2⟩⟩

theorem distances_dist (c : Class X Torus) (n : ℕ) :
    let _ := unitaryMetric B e hd
    distances e.toLinearMap d c n = dist 0 (n • c) := by
  change _ = quotientLength _ _ (n • c - 0)
  rw [sub_zero]
  rfl

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable (e' : Class X ℝ ≃ₗ[ℝ] E') {d' : ℝ} (hd' : Larger e'.toLinearMap d')

include B hd hd' in
theorem metric_compare :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Class X Torus, quotientLength e.toLinearMap d z ≤
      C * quotientLength e'.toLinearMap d' z := by
  obtain ⟨J,H,V,hv,hc,rep⟩ := class_cover B
  obtain ⟨L,hL,f⟩ := compare_distance B hv hd
  obtain ⟨K,hK,g⟩ := reverse_distance hc rep e' hd'
  refine ⟨L*K,mul_pos hL hK,?_⟩
  intro z
  obtain ⟨a,ha,rfl⟩ := rep Torus z
  rw [mul_assoc]
  exact (f _ ha).trans (mul_le_mul_of_nonneg_left (g _ ha) hL.le)

include B hd hd' in
theorem intrinsic (hn : ¬ IsOfFinAddOrder c) :
    Rate.alpha (distances e.toLinearMap d c) = Rate.alpha (distances e'.toLinearMap d' c) := by
  obtain ⟨C,hC,f⟩ := metric_compare (B := B) (e := e) (hd := hd) (e' := e') (hd' := hd')
  obtain ⟨D,hD,g⟩ := metric_compare (B := B) (e := e') (hd := hd') (e' := e) (hd' := hd)
  exact (distance_data (B := B) (e := e) (hd := hd) hn).equivalent
    (distance_data (B := B) (e := e') (hd := hd') hn) hC hD
    (fun n _ => f (n • c)) (fun n _ => g (n • c))

end ANNS.ChapterIII.FiberExpansion.Overlap

