module

public import Oka.HyperFibreMapNumbers
public import Oka.ConstructibleAgreement

/-! Degreewise constructibility of the cokernel dimension of the actual fibre map without local finiteness of the supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)

include p l in
theorem prefix_point_change (k : Z ⟶ Y) (z : Z) (n : ℤ)
    (h : ComplexOn f (prefixTo K (n+1)) k z) :
    IsIso (hyperChange (baseToPoint (pullback.snd f k) z) (changed (pullback.fst f k) K) n) := by
  let j := pullback.fst f k
  let g := pullback.snd f k
  let d := baseToPoint g z
  have u := changed_terms (prefix_terms p l (n+1)) (FibreProduct.canonical f k)
  apply (change_prefix d (changed j K) n (n+1) (by omega)).mpr
  apply (change_iso d (mapWindow (pull j) K ((-(n+1) : ℤ) : EInt) ⊤) n).mp
  exact complex_change u d (fun _ => h) n

include p l q c

include s in
theorem push_corank_stratified (n : ℤ) :
    Stratified Z (corank ((pushFunctor j g n).map φ)) :=
  cokernel_stratified _ (original_coherent g (changed j K)
    (fun r => proper_module s (p r)) (fun r => coherent_pull _ (l r)) n).1
    (original_coherent g (changed j L)
      (fun r => proper_module s (q r)) (fun r => coherent_pull _ (c r)) n)

theorem hyper_corank_degree (n : ℤ) :
    Stratified Y (fun y => hyperCorank f φ y n) := by
  apply Constructible.of_agreement
  intro Z k w a b
  let s := FibreProduct.canonical f k
  have u := (complex_general (prefix_terms p l (n+1))).and
    (complex_general (prefix_terms q c (n+1)))
  obtain ⟨S,h,d,e⟩ := u Z k w b
  obtain ⟨z,_,v⟩ := d.inter_open_nonempty _ isOpen_univ a.1
  refine ⟨_,S,push_corank_stratified p l q c s φ n,h,⟨z,v⟩,?_⟩
  intro x y
  let _ := prefix_point_change p l k x n (e x y).1
  let _ := prefix_point_change q c k x n (e x y).2
  exact hyper_corank_eq p l q c s φ
end Oka.Grauert.AnalyticSpace.Cohomology
