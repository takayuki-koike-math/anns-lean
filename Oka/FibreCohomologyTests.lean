module

public import Oka.FibreCohomologyConstructible
public import Oka.FibreCohomologyExactLinear
public import Oka.FibreCohomologyLaws

/-! Degrees in which fibre cohomology maps are injective, surjective, bijective or exact in the middle. -/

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
variable (u : M ⟶ N) (v : N ⟶ L)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
variable (p : ProperSupport f.base L) (c : Coherent X.R L)

include h m in
theorem injective_iff (q : ℕ) (y : Y) :
    Function.Injective (atFibre f u q y) ↔ nullities f u y q = 0 := by
  let _ := fibre_finite f M q y h m
  exact injective_test (atFibre f u q y)

include l n in
theorem surjective_iff (q : ℕ) (y : Y) :
    Function.Surjective (atFibre f u q y) ↔ cokernels f u y q = 0 := by
  let _ := fibre_finite f N q y l n
  exact surjective_test (atFibre f u q y) (balance u l n y q)

include l n in
theorem exact_iff (q : ℕ) (y : Y) :
    Function.Exact (atFibre f u q y) (atFibre f v q y) ↔
      images f (u ≫ v) y q = 0 ∧ images f u y q = nullities f v y q := by
  let _ := fibre_finite f N q y l n
  unfold images nullities
  rw [atFibre_comp]
  exact exact_linear _ _

include h m l n

theorem injective : Stratified Y (fun y => {q | Function.Injective (atFibre f u q y)}) := by
  have e : (fun y => {q | Function.Injective (atFibre f u q y)}) =
      fun y => {q | nullities f u y q = 0} :=
    funext fun y => Set.ext fun q => injective_iff u h m q y
  rw [e]
  exact (nullities_stratified u h m l n).map (fun a => {q | a q = 0})

theorem surjective : Stratified Y (fun y => {q | Function.Surjective (atFibre f u q y)}) := by
  have e : (fun y => {q | Function.Surjective (atFibre f u q y)}) =
      fun y => {q | cokernels f u y q = 0} :=
    funext fun y => Set.ext fun q => surjective_iff u l n q y
  rw [e]
  exact (cokernels_stratified u h m l n).map (fun a => {q | a q = 0})

theorem bijective : Stratified Y (fun y => {q | Function.Bijective (atFibre f u q y)}) :=
  (injective u h m l n).combine (surjective u h m l n) (· ∩ ·)

include p c

theorem exact_degrees :
    Stratified Y (fun y => {q | Function.Exact (atFibre f u q y) (atFibre f v q y)}) := by
  have e : (fun y => {q | Function.Exact (atFibre f u q y) (atFibre f v q y)}) =
      fun y => {q | images f (u ≫ v) y q = 0 ∧ images f u y q = nullities f v y q} :=
    funext fun y => Set.ext fun q => exact_iff u v l n q y
  rw [e]
  exact (images_stratified (u ≫ v) h m p c).combine
    ((images_stratified u h m l n).pair (nullities_stratified v l n p c))
    (fun a b => {q | a q = 0 ∧ b.1 q = b.2 q})
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
