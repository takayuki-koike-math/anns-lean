module

public import ANNS.ChapterIII.FiberProductSeries

/-! # ANNS III.2.206. A single geometric majorant for both tails of a Laurent primitive -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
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
variable {δ : ℕ → ℝ} {ρ : ℝ} {Q : Shrink U}

theorem geometric {c C p L b : ℝ} {v z : ℂ} {n : ℕ}
    (hc : 0 < c) (hb : 0 < b) (hz : ‖z‖ ≤ L)
    (h : c * b ^ n * ‖v‖ ≤ C * p ^ n) :
    ‖v * z ^ n‖ ≤ C / c * (p * L / b) ^ n := by
  have k : ‖v‖ ≤ C * p ^ n / (c * b ^ n) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h
  rw [norm_mul,norm_pow]
  refine (mul_le_mul k (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
    ((norm_nonneg v).trans k)).trans_eq ?_
  rw [div_pow,mul_pow]
  ring

def ControlledTail (W : Opens X) (A : Opens ℂ) (δ : ℕ → ℝ)
    (v : ℕ → X → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ w ∈ A, ∃ p : ℝ, 0 < p ∧ p * ‖g w‖ < Rate.alpha δ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : X), x ∈ W →
      δ (n+1) * ‖v n x‖ ≤ C * p ^ (n+1)

variable {v : ℕ → X → ℂ} {g : ℂ → ℂ}

theorem ControlledTail.normal (h : ControlledTail W A δ v g) (d : Rate.Data δ)
    (hg : ContinuousOn g A) : Normal W A (fun n x z => v n x * g z ^ (n+1)) := by
  intro w hw
  obtain ⟨p,hp,k,C,hC,t⟩ := h w hw
  obtain ⟨b,hb,k'⟩ := exists_between k
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb
  obtain ⟨c,hc,l⟩ := d.lower hb' k'
  obtain ⟨L,hL,hL'⟩ := exists_between ((lt_div_iff₀' hp).mpr hb)
  let V : Opens ℂ := ⟨(A : Set ℂ) ∩ (fun z => ‖g z‖) ⁻¹' Iio L,
    hg.norm.isOpen_inter_preimage A.isOpen isOpen_Iio⟩
  let q := p * L / b
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hp.le ((norm_nonneg _).trans hL.le)) hb'.le
  have hq' : q < 1 := (div_lt_one hb').mpr ((lt_div_iff₀' hp).mp hL')
  refine ⟨V,⟨hw,hL⟩,fun _ hz => hz.1,fun n => C / c * q ^ (n+1),?_,?_⟩
  · simpa only [pow_succ,mul_assoc] using
      (((summable_geometric_of_lt_one hq hq').mul_left (C / c)).mul_right q)
  intro n x hx z hz
  exact geometric hc hb' (le_of_lt (show ‖g z‖ < L from hz.2))
    ((mul_le_mul_of_nonneg_right (l _ (Nat.succ_pos n)) (norm_nonneg _)).trans (t n x hx))

theorem ControlledTail.sum (h : ControlledTail W A δ v g) (d : Rate.Data δ)
    (hv : ∀ n x, x ∈ W → B.Good (v n) x) (hg : AnalyticOnNhd ℂ g A) :
    ∃ s : X → ℂ → ℂ, ProductHol B W A s ∧
      ∀ x ∈ W, ∀ w ∈ A, HasSum (fun n : ℕ => v n x * g w ^ (n+1)) (s x w) :=
  ⟨_,(h.normal d hg.continuousOn).sum (fun n =>
    (ProductHol.of_base A (hv n)).mul (ProductHol.of_fiber B W
      (fun z hz => (hg z hz).pow (n+1))))⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
