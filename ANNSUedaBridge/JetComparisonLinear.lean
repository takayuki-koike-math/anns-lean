module

public import ANNSUedaBridge.JetComparisonProjection

/-! # ANNS IV.2.28. Formula (283) as a linear equivalence to compatible vectors, including its inverse -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



variable (A : ANM) [CompactSpace A.center.space] {F G : Sh A.X}
    (hF : Coherent F) (q : ℕ)

/-- Equation (283) as a complex-linear equivalence with the actual
subspace of compatible families of finite cohomology classes. -/
def linear_283 : onFormal A.I F q ≃ₗ[ℂ] compatible A.I F q :=
  LinearEquiv.ofBijective (linearComparisonMap A hF q)
    ⟨coefficients_injective A hF q,coefficients_surjective A hF q⟩

theorem linear_283_apply (x : onFormal A.I F q) (n : ℕ) :
    (linear_283 A hF q x).val n = coefficient A hF q n x :=
  formalCoefficient_apply A hF q n x

theorem linear_283_comparison (x : onFormal A.I F q) :
    (linear_283 A hF q x).val = Towers.evaluate ((jetComparison A hF q).hom x) :=
  funext fun i => (coefficient_π A hF q i x).symm

theorem linear_283_rho (x : onCenter A.I F q) (n : ℕ) :
    (linear_283 A hF q (rhoHatLinear A.I F q x)).val n = rhoLinear A.I F q n x := by
  rw [linear_283_apply]
  exact ConcreteCategory.congr_hom (rhoHat_coefficient A hF q n) x

theorem linear_283_inverse (w : compatible A.I F q) (n : ℕ) :
    coefficient A hF q n ((linear_283 A hF q).symm w) = w.val n := by
  rw [← linear_283_apply,LinearEquiv.apply_symm_apply]

theorem unique_formal_class (w : ∀ i, onJet A.I F q i)
    (e : ∀ i j (d : i ≤ j), truncation A.I F q d (w j) = w i) :
    ∃! x : onFormal A.I F q, ∀ i, coefficient A hF q i x = w i := by
  let u : compatible A.I F q := ⟨w,e⟩
  exact ⟨(linear_283 A hF q).symm u,linear_283_inverse A hF q u,
    fun x v => coefficients_ext A hF q fun i =>
      (v i).trans (linear_283_inverse A hF q u i).symm⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
