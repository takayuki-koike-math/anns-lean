module

public import ANNS.ChapterIII.SamuelBasisApprox

/-! # ANNS III.2.71–72. Reconstruction from the normalized Taylor columns -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}

variable [Fintype σ] [DecidableEq σ]

variable {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
    {w₀ : Transport β ι}
variable {o : MonomialOrder ι} {M : Submodule A (Multiset ι → A)}

open Matrix
namespace Square

variable (a₀ : Square w I H k p z)
include a₀

theorem normalized_source (j : σ) : w.normalized p z j ∈ w.source I := by
  have e : w.normalized p z j = ∑ i, (w.table p z)⁻¹ i j • w.series (z i) := by
    funext s
    rw [Axes.normalized_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    (w.source I).smul_mem _ (w.series_mem (a₀.inside i))

theorem original (j : σ) :
    w.series (z j) = ∑ i, w.op (p i) (z j) • w.normalized p z i := by
  funext s
  rw [Finset.sum_apply]
  let v := fun i => w.op s (z i)
  have e : v = (v ᵥ* (w.table p z)⁻¹) ᵥ* (w.table p z) := by
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ a₀.unit,Matrix.vecMul_one]
  refine (congrFun e j).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
