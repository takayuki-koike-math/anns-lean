module

public import Oka.ResidueRankDefect
public import Oka.ConstructibleAgreement

/-! The sequences of the ranks, nullities and cokernel dimensions of specialization are constructible even without flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem comparison_stratified (s : IsPullback j g f k) :
    Stratified Z (fun z q => corank (change s q M) z) :=
  of_conditions (cokernel_conditions (proper_module s h) (coherent_pull j m)
    (L := fun q => (pull k).obj ((image f q).obj M)) (fun q => change s q M)
    (fun q => (coherent_pull k (on_support f h m q)).1))

theorem defects_stratified : Stratified Y (defects f M) := by
  apply of_agreement
  intro Z k _ l b
  let s := FibreProduct.canonical f k
  have p := proper_module s h
  have c := coherent_pull (pullback.fst f k) m
  obtain ⟨_,_,a⟩ := (Cohomology.Generic.dense p c b).inter_open_nonempty _ isOpen_univ l.1
  exact ⟨_,_,comparison_stratified h m s,Cohomology.Generic.analytic p c,
    ⟨_,a⟩,fun z t => funext (from_comparison h m s t)⟩

theorem ranks_stratified : Stratified Y (ranks f M) := by
  have e : ranks f M = fun y q => Cohomology.Generic.numbers f M y q - defects f M y q := by
    funext y q
    unfold Cohomology.Generic.numbers
    rw [← balance h m]
    omega
  rw [e]
  exact (Cohomology.Generic.stratified h m).combine (defects_stratified h m)
    (fun a b q => a q - b q)

theorem kernels_stratified : Stratified Y (kernels f M) := by
  have e : kernels f M = fun y q => sizes f M y q - ranks f M y q := by
    funext y q
    rw [← nullity h m]
    omega
  rw [e]
  exact (sizes_stratified h m).combine (ranks_stratified h m) (fun a b q => a q - b q)

theorem joint : Stratified Y (fun y =>
    (sizes f M y, Cohomology.Generic.numbers f M y, ranks f M y, kernels f M y, defects f M y)) :=
  (sizes_stratified h m).pair ((Cohomology.Generic.stratified h m).pair
    ((ranks_stratified h m).pair ((kernels_stratified h m).pair (defects_stratified h m))))
end Oka.Grauert.AnalyticSpace.ResidueRank
