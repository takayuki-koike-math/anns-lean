module

public import Oka.FibreCohomologyFunctor
public import Oka.FibreCohomologyTests

/-! The actual ModuleCat homology of the complex induced on fibre cohomology, uniformly over all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable (S : ShortComplex (SheafOfModules.{0} X.R))
variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)

def homologyDimension (f : X ⟶ Y) (S : ShortComplex (SheafOfModules.{0} X.R))
    (y : Y) (q : ℕ) :=
  Module.finrank ℂ ↥(S.map (functor f q y)).homology

include l n in
theorem homology_balance (y : Y) (q : ℕ) :
    homologyDimension f S y q + images f S.f y q = nullities f S.g y q := by
  have : FiniteDimensional ℂ ↥(S.map (functor f q y)).X₂ := fibre_finite f S.X₂ q y l n
  exact moduleCat_balance (S.map (functor f q y))

theorem exact_test (f : X ⟶ Y) (y : Y) (q : ℕ) :
    (S.map (functor f q y)).Exact ↔ Function.Exact (atFibre f S.f q y) (atFibre f S.g q y) := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker,LinearMap.exact_iff]
  exact eq_comm

include h m l n p c

theorem homology_stratified : Stratified Y (homologyDimension f S) := by
  have e : homologyDimension f S = fun y q => nullities f S.g y q - images f S.f y q := by
    funext y q
    rw [← homology_balance S l n]
    omega
  rw [e]
  exact (nullities_stratified S.g l n p c).combine (images_stratified S.f h m l n)
    (fun a b q => a q - b q)

theorem exact_stratified :
    Stratified Y (fun y => {q | (S.map (functor f q y)).Exact}) := by
  have e : (fun y => {q | (S.map (functor f q y)).Exact}) =
      fun y => {q | Function.Exact (atFibre f S.f q y) (atFibre f S.g q y)} :=
    funext fun y => Set.ext fun q => exact_test S f y q
  rw [e]
  exact exact_degrees S.f S.g h m l n p c
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
