module

public import Oka.HyperBoundaryEuler
public import Oka.CohomologyDoubleTotal

/-! Euler–Poincaré for an additive invariant and any alternating system of weights, without choosing an interval. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
namespace AdditiveInvariant
variable {ι : Type} {c : ComplexShape ι} {K : HomologicalComplex D c} {F : Finset ι}
variable (u : AdditiveInvariant P w)
include u
variable (t : ∀ i, P (K.X i)) (z : ∀ i ∉ F, IsZero (K.X i))
variable {s : ι → ℤ} (e : Alternates c s)
include t z e

theorem finite_euler :
    ∑ i ∈ F, s i * w (K.X i) = ∑ i ∈ F, s i * w (K.homology i) := by
  have b (i : ι) : w (K.X i) = w (K.homology i) +
      (w (Abelian.image (K.d (c.prev i) i)) + w (Abelian.image (K.d i (c.next i)))) := by
    rw [← add_assoc]
    exact u.homology_add (K.sc i) (t _) (t _) (t _)
  simp_rw [b,mul_add,Finset.sum_add_distrib]
  rw [u.cancel z e,add_zero]

theorem euler :
    weightSum s (fun i => w (K.X i)) = weightSum s (fun i => w (K.homology i)) := by
  have g : ∀ i ∉ F, w (K.homology i) = 0 := by
    intro i l
    have b : K.ExactAt i :=
      (exactAt_iff _ _).mpr (ShortComplex.exact_of_isZero_X₂ _ (z i l))
    exact u.vanishes b.isZero_homology
  rw [weightSum_eq s (F := F) (fun i h => u.vanishes (z i h)),weightSum_eq s g]
  exact u.finite_euler t z e
end AdditiveInvariant
end Oka.Grauert.Hyper.Numeric
