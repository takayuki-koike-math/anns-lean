module

public import Oka.CohomologyDoubleBox
public import Oka.CohomologyDoubleRowSums

/-! A weighted threefold Euler characteristic with no choice of truncation in its definition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {K : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {P : Finset τ} {R : Finset ι} {Q : Finset ℕ}
variable {u : τ → ℤ} {w : ι → ℤ}
variable {h : τ → ι → ℕ → ℕ}

def weightSum {ι : Type} (w : ι → ℤ) (h : ι → ℤ) := ∑ᶠ i, w i * h i

theorem weightSum_eq {ι : Type} (w : ι → ℤ) {h : ι → ℤ} {F : Finset ι}
    (e : ∀ i ∉ F, h i = 0) : weightSum w h = ∑ i ∈ F, w i * h i := by
  apply finsum_eq_sum_of_support_subset
  intro i t
  exact Classical.byContradiction fun a => t (show w i * h i = 0 by rw [e i a,mul_zero])

theorem weightSum_zero {ι : Type} (w : ι → ℤ) {h : ι → ℤ} (e : ∀ i, h i = 0) :
    weightSum w h = 0 := by
  rw [weightSum_eq w (F := ∅) (fun i _ => e i),Finset.sum_empty]

def total (u : τ → ℤ) (w : ι → ℤ) (h : τ → ι → ℕ → ℕ) : ℤ :=
  weightSum u fun p => weightSum w fun r => weightSum (fun q => (-1 : ℤ) ^ q) fun q => h p r q

theorem row_total (e : Fits P R Q h) (u : τ → ℤ) (w : ι → ℤ) :
    total u w h =
      ∑ p ∈ P, u p * ∑ r ∈ R, w r * ∑ q ∈ Q, (-1 : ℤ) ^ q * (h p r q : ℤ) := by
  have l (p : τ) : weightSum w (fun r =>
      weightSum (fun q => (-1 : ℤ) ^ q) (fun q => (h p r q : ℤ))) =
        ∑ r ∈ R, w r * ∑ q ∈ Q, (-1 : ℤ) ^ q * (h p r q : ℤ) := by
    rw [weightSum_eq w (F := R) (fun r a => weightSum_zero _ fun q =>
      Nat.cast_eq_zero.mpr (Classical.byContradiction fun b => a (e p r q b).2.1))]
    refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) (weightSum_eq _ ?_)
    exact fun q a => Nat.cast_eq_zero.mpr (Classical.byContradiction fun b => a (e p r q b).2.2)
  unfold total
  rw [weightSum_eq u (F := P) (fun p a => weightSum_zero _ fun r => weightSum_zero _ fun q =>
    Nat.cast_eq_zero.mpr (Classical.byContradiction fun b => a (e p r q b).1))]
  exact Finset.sum_congr rfl fun p _ => congrArg (u p * ·) (l p)

theorem fibre_total (e : Fits P R Q h) (u : τ → ℤ) (w : ι → ℤ) :
    total u w h =
      ∑ q ∈ Q, (-1 : ℤ) ^ q * ∑ p ∈ P, u p * ∑ r ∈ R, w r * (h p r q : ℤ) := by
  rw [row_total e]
  have l (p : τ) := swap w (fun q => (-1 : ℤ) ^ q) R Q (fun r q => (h p r q : ℤ))
  simp_rw [l]
  exact swap u (fun q => (-1 : ℤ) ^ q) P Q (fun p q => ∑ r ∈ R, w r * (h p r q : ℤ))
end Oka.Grauert.AnalyticSpace.Cohomology.Double
