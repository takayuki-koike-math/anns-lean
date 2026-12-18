module

public import Oka.ResidueRankConstructible
public import Oka.ResidueRankLinear

/-! The full sets of injective, surjective and bijective specialization degrees vary constructibly over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem injective_iff (q : ℕ) (y : Y) :
    Function.Injective (Cohomology.beta f M q y) ↔ kernels f M y q = 0 := by
  let _ := LocalRank.finite Y.T Y.scalars _ y Y.atlas (RingHom.ext (reduce_constant Y))
    (on_support f h m q).1
  exact injective_test (Cohomology.beta f M q y)

theorem surjective_iff (q : ℕ) (y : Y) :
    Function.Surjective (Cohomology.beta f M q y) ↔ defects f M y q = 0 := by
  let _ := Cohomology.fibre_finite f M q y h m
  exact surjective_test (Cohomology.beta f M q y) (balance h m y q)

theorem bijective_iff (q : ℕ) (y : Y) :
    Function.Bijective (Cohomology.beta f M q y) ↔
      kernels f M y q = 0 ∧ defects f M y q = 0 :=
  and_congr (injective_iff h m q y) (surjective_iff h m q y)

theorem mono : Stratified Y (fun y => {q | Mono (Cohomology.pointMap f M q y)}) := by
  have e : (fun y => {q | Mono (Cohomology.pointMap f M q y)}) =
      fun y => {q | kernels f M y q = 0} :=
    funext fun y => Set.ext fun q =>
      (Cohomology.beta_injective f M q y).symm.trans (injective_iff h m q y)
  rw [e]
  exact (kernels_stratified h m).map (fun v => {q | v q = 0})

theorem epi : Stratified Y (fun y => {q | Epi (Cohomology.pointMap f M q y)}) := by
  have e : (fun y => {q | Epi (Cohomology.pointMap f M q y)}) =
      fun y => {q | defects f M y q = 0} :=
    funext fun y => Set.ext fun q =>
      (Cohomology.beta_onto f M q y).symm.trans (surjective_iff h m q y)
  rw [e]
  exact (defects_stratified h m).map (fun v => {q | v q = 0})

theorem iso : Stratified Y (fun y => {q | IsIso (Cohomology.pointMap f M q y)}) := by
  have e : (fun y => {q | IsIso (Cohomology.pointMap f M q y)}) =
      fun y => {q | kernels f M y q = 0 ∧ defects f M y q = 0} :=
    funext fun y => Set.ext fun q =>
      (Cohomology.beta_bijective f M q y).symm.trans (bijective_iff h m q y)
  rw [e]
  exact (kernels_stratified h m).combine (defects_stratified h m)
    (fun v w => {q | v q = 0 ∧ w q = 0})
end Oka.Grauert.AnalyticSpace.ResidueRank
