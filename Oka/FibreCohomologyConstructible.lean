module

public import Oka.FibreCohomologyDimensions
public import Oka.ConstructibleAgreement

/-! Simultaneous constructibility in every degree for a morphism of coherent sheaves with proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}

variable (u : M ⟶ N) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
include h m l n

theorem after_stratified (s : IsPullback j g f k) :
    Stratified Z (fun z q => after j g u q z) :=
  of_conditions (cokernel_conditions (proper_module s l) (coherent_pull j n)
    (L := fun q => (image g q).obj ((pull j).obj M))
    (fun q => (image g q).map ((pull j).map u))
    (fun q => (on_support g (proper_module s h) (coherent_pull _ m) q).1))

theorem cokernels_stratified : Stratified Y (cokernels f u) := by
  apply of_agreement
  intro Z k _ a b
  let s := FibreProduct.canonical f k
  have p := proper_module s h
  have c := coherent_pull (pullback.fst f k) m
  have r := proper_module s l
  have d := coherent_pull (pullback.fst f k) n
  have A := Generic.analytic p c
  have B := Generic.analytic r d
  have e := (Generic.dense p c b).inter_of_isOpen_left (Generic.dense r d b)
    A.closed.isOpen_compl
  obtain ⟨z,_,w⟩ := e.inter_open_nonempty _ isOpen_univ a.1
  refine ⟨_,_,after_stratified u h m l n s,AnalyticSets.union A B,
    ⟨z,fun v => v.elim w.1 w.2⟩,?_⟩
  intro x t
  exact funext (comparison s u h m l n (z := x) (fun v => t (.inl v)) (fun v => t (.inr v)))

theorem images_stratified : Stratified Y (images f u) := by
  have e : images f u = fun y q => Generic.numbers f N y q - cokernels f u y q := by
    funext y q
    unfold Generic.numbers
    rw [← balance u l n]
    omega
  rw [e]
  exact (Generic.stratified l n).combine (cokernels_stratified u h m l n) (fun a b q => a q - b q)

theorem nullities_stratified : Stratified Y (nullities f u) := by
  have e : nullities f u = fun y q => Generic.numbers f M y q - images f u y q := by
    funext y q
    unfold Generic.numbers
    rw [← nullity u h m]
    omega
  rw [e]
  exact (Generic.stratified h m).combine (images_stratified u h m l n) (fun a b q => a q - b q)

theorem joint : Stratified Y (fun y =>
    (Generic.numbers f M y, Generic.numbers f N y, images f u y, nullities f u y, cokernels f u y)) :=
  (Generic.stratified h m).pair ((Generic.stratified l n).pair
    ((images_stratified u h m l n).pair ((nullities_stratified u h m l n).pair
      (cokernels_stratified u h m l n))))
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
