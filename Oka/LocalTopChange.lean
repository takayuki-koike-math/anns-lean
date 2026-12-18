module

public import Oka.LocalDimension
public import Oka.LocalChange

/-! In the top relative cohomological degree the comparison already is an isomorphism at each power of the local ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)
variable (hp : P.closedAt D)
variable (hi : I ≤ maximal D p)
variable (ht : AtMost u q p (moduleSupport M)) (hM : Coherent R M)


include a b hf hp hi ht hM

theorem top_lift (n : ℕ) : Function.Surjective (specialize u M q c p P a hp n) := by
  have h := Adic.top_lift (openLift u P.U) q (subScalars P.U c) P.x
    (AtMost.upper _ _ _ (dimension_open u M q c p P a b hf hp hi |>.mp ht) le_rfl)
    (Subset.refl _) (Open.coherent _ hM) (mixed P.list n)
  exact (excision u M q c p P a hp n).surjective.comp
    (h.comp (germOpen u M q c p P).surjective)

theorem top_kernel (n : ℕ) :
    (specialize u M q c p P a hp n).ker = filtration u M q c p I n := by
  refine le_antisymm ?_ (filtration_le u M q c p P a hp n)
  intro v h
  apply (mem_filtration u M q c p P v n).mpr
  exact Adic.top_kernel (openLift u P.U) q (subScalars P.U c) P.x
    (AtMost.upper _ _ _ (dimension_open u M q c p P a b hf hp hi |>.mp ht) le_rfl)
    (Subset.refl _) (Open.coherent _ hM) (mixed P.list n)
    ((specialize_zero u M q c p P a hp n v).mp h)

theorem top_change (n : ℕ) : Function.Bijective (change u M q c p P a hp n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← top_kernel u M q c p P a b hf hp hi ht hM n]
    exact hx
  · intro y
    obtain ⟨x,rfl⟩ := top_lift u M q c p P a b hf hp hi ht hM n y
    exact ⟨Submodule.Quotient.mk x,rfl⟩

def topEquiv (n : ℕ) :
    jet u M q c p I n ≃ₗ[ℂ] ↥(cohomology u M q c p P n) :=
  LinearEquiv.ofBijective _ (top_change u M q c p P a b hf hp hi ht hM n)

theorem top_restriction (k n : ℕ) : Function.Surjective (transition u M q c p P k n) := by
  intro x
  obtain ⟨x,rfl⟩ := top_lift u M q c p P a b hf hp hi ht hM n x
  exact ⟨_,transition_specialize u M q c p P a hp k n x⟩

end Oka.Grauert.LocalAdic
