module

public import Oka.HyperPartialJump
public import Oka.ConstructibleGeneric

/-! Specialization from any set of constant profile and the generic profile on an irreducible analytic subset of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
variable (s : IsPullback j g f k)
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open CurveSelection
variable (b' : ∀ z i, FlatAlong f.lift (K.obj.X i) z X.scalars)
open Hyper.Numeric
variable {r u : ℤ} [K.obj.IsStrictlyGE r]
open AnalyticSets
variable {E F : Set Y} {v : ℤ → ℕ}

include t

include a in
theorem morse_from_closure (h : y ∈ closure E) (c : ∀ z ∈ E, fibreSize f K z = v) :
    Morse r (fibreSize f K y) v := by
  obtain ⟨z,p,s⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (near_morse t a r)).exists
  rw [c z p] at s
  exact s

theorem generic_morse (e : AnalyticSubset Y.A E) (b : Irreducible Y.A E) :
    ∃ (v : ℤ → ℕ) (F : Set Y), AnalyticSubset Y.A F ∧ F ⊂ E ∧ closure (E \ F) = E ∧
      (∀ z ∈ E \ F, fibreSize f K z = v) ∧
      ∀ z ∈ E, (∀ i, FlatAlong f.lift (K.obj.X i) z X.scalars) →
        Morse r (fibreSize f K z) v := by
  obtain ⟨v,F,d,u,h,c⟩ := (fibre_stratified t).generic e b
  exact ⟨v,F,d,u,h,c,fun z l a => morse_from_closure t a (h.symm ▸ l) c⟩

include b' in
theorem morse_jump (P : (ℤ → ℕ) → Prop)
    (h : ∀ g d, Morse r g d → P d → P g) :
    AnalyticSubset Y.A {z | P (fibreSize f K z)} := by
  apply near_increasing (fibre_stratified t) P
  exact fun x => (near_morse t (b' x) r).mono fun _ e => h _ _ e

include b' in
theorem morse_locus (v : ℤ → ℕ) :
    AnalyticSubset Y.A {z | Morse r (fibreSize f K z) v} :=
  morse_jump t b' (r := r) _ (fun _ _ a b => Morse.trans a b)
end Oka.Grauert.AnalyticSpace.Cohomology
