module

public import Oka.EulerFamily

/-! Finite alternating sums ending with a positive term have analytic jump loci as well. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {h : ℕ → Y → ℕ} {m : ℕ}

def partialEuler (h : ℕ → Y → ℕ) (q : ℕ) (p : Y) : ℤ :=
  ∑ i ∈ Finset.range (q+1), (-1 : ℤ) ^ (q-i) * (h i p : ℤ)

omit [TopologicalSpace Y] in
theorem partial_step (q : ℕ) (p : Y) :
    partialEuler h (q+1) p = h (q+1) p - partialEuler h q p := by
  unfold partialEuler
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,one_mul,add_comm,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
  have := Finset.mem_range.mp hi
  rw [show q+1-i=q-i+1 by omega,pow_succ,mul_neg_one,neg_mul]

variable {D c}

theorem Calculates.partial_eq (r : Calculates D c h p) (q : ℕ) :
    partialEuler h q p = (-1 : ℤ) ^ q * euler h p + alternating h (q+1) p := by
  induction q with
  | zero =>
    simpa [partialEuler,euler] using (r.step 0).symm
  | succ q ih =>
    rw [partial_step,ih,pow_succ,mul_neg_one,neg_mul]
    have := r.step (q+1)
    omega

variable (r : ∀ p, Calculates D c h p) (hr : Coherent S (SheafOfModules.unit S))
variable (e : IsLocallyConstant (euler h))
include r hr e

theorem partial_jump (q : ℕ) (j : ℤ) :
    AnalyticSubset B {p | j ≤ partialEuler h q p} := by
  apply analytic_iff_equations.mpr
  intro p
  apply (alternating_equations r hr (q+1) (j - (-1 : ℤ)^q * euler h p) p).congr
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp e p] with y hy
  rw [(r y).partial_eq,hy]
  omega

theorem partial_upper (q : ℕ) : UpperSemicontinuous (partialEuler h q) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun j => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (partial_jump r hr e q j).closed.isOpen_compl
end Oka.Grauert.Perfect
