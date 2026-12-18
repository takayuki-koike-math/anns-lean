module

public import Oka.CohomologyDoubleTotal
public import Oka.AnalyticSpaceCohomologyVariation

/-! The threefold Euler characteristic of successive fibre homologies equals that of the original terms. -/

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

def characteristic (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d)
    (u : τ → ℤ) (w : ι → ℤ) (y : Y) := total u w (sizes f A y)

theorem characteristic_stratified (t : ProperFamily f A.X) (u : τ → ℤ) (w : ι → ℤ) :
    Stratified Y (characteristic f A u w) :=
  (stratified t).map (total u w)

theorem weight_euler (h : ℕ → Y → ℕ) (y : Y) :
    weightSum (fun q => (-1 : ℤ) ^ q) (fun q => (h q y : ℤ)) = Perfect.euler h y := by
  simp only [weightSum,Perfect.euler,Perfect.alternating,Nat.zero_add]

theorem term_euler (e : Fits P R Q (terms f A y)) (u : τ → ℤ) (w : ι → ℤ) :
    total u w (terms f A y) =
      ∑ p ∈ P, u p * ∑ r ∈ R, w r * Perfect.euler (dimension f ((A.X p).X r)) y := by
  rw [row_total e]
  refine Finset.sum_congr rfl fun p _ => congrArg (u p * ·) ?_
  refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
  rw [← weight_euler]
  exact (weightSum_eq _ (F := Q) fun q a =>
    Nat.cast_eq_zero.mpr (Classical.byContradiction fun b => a (e p r q b).2.2)).symm

variable (t : ProperFamily f A.X) (l : Alternates d u) (h : Alternates c w)
include t l h

theorem calculate (e : Fits P R Q (terms f A y)) :
    characteristic f A u w y = total u w (terms f A y) := by
  rw [characteristic,fibre_total (e.sizes_fit t),fibre_total e]
  refine Finset.sum_congr rfl fun q _ => congrArg ((-1 : ℤ) ^ q * ·) ?_
  exact double_sum t l h (fun p r a => ⟨(e p r q a).1,(e p r q a).2.1⟩)

theorem euler_formula (e : Fits P R Q (terms f A y)) :
    characteristic f A u w y =
      ∑ p ∈ P, u p * ∑ r ∈ R, w r * Perfect.euler (dimension f ((A.X p).X r)) y :=
  (calculate t l h e).trans (term_euler e u w)

theorem independent (y : Y) : characteristic f A u w y = total u w (terms f A y) := by
  obtain ⟨P,R,Q,e⟩ := local_box t y
  exact calculate t l h e.self_of_nhds
end Oka.Grauert.AnalyticSpace.Cohomology.Double
