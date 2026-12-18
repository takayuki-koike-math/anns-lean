module

public import Oka.FormalComparisonLift
public import Oka.FormalComparisonMiddle
public import Oka.FormalComparisonTransfer

/-! The kernel and cokernel of a map of inverse limits of infinitesimal cohomology groups are the completions of the stalks of the corresponding coherent sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hp : P.closedAt D)

def includeKernel (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M)
    (hM : Coherent R M) (hp : P.closedAt D) :
    ↥(complete c (kernel (derivedMap u w q)) p D I) →ₗ[ℂ] compatible u M q c p P :=
  (fibreEquiv u M q c p P a b hf hM hp).toLinearMap.comp
    (completed D c p I (kernel.ι (derivedMap u w q)))

def obstructionMap (a : Atlas A) (b : Atlas B) (hk : ProperSupport f N)
    (hN : Coherent R N) (hp : P.closedAt D) :
    compatible u N q c p P →ₗ[ℂ] ↥(complete c (obstruction u w q) p D I) :=
  (completed D c p I (cokernel.π (derivedMap u w q))).comp
    (fibreEquiv u N q c p P a b hk hN hp).symm.toLinearMap

include a b hf hM hp

theorem include_injective : Function.Injective (includeKernel u w q c p P a b hf hM hp) :=
  (fibreEquiv u M q c p P a b hf hM hp).injective.comp
    (FormalComparison.injective D c p I (kernel.ι (derivedMap u w q)) b (grauert_on_support u a b hf hM q).1)

include hk hN
omit hf hM in
theorem obstruction_surjective :
    Function.Surjective (obstructionMap u w q c p P a b hk hN hp) :=
  (FormalComparison.onto D c p I (cokernel.π (derivedMap u w q))).comp
    (fibreEquiv u N q c p P a b hk hN hp).symm.surjective

theorem via_system :
    via (fibreEquiv u M q c p P a b hf hM hp) (fibreEquiv u N q c p P a b hk hN hp)
      (onMap u w q c p I) = system u w q c p P := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (fibreEquiv u M q c p P a b hf hM hp).surjective v
  rw [via_apply]
  exact FormalComparison.natural u w q c p P a hp x

theorem left :
    Function.Exact (includeKernel u w q c p P a b hf hM hp) (system u w q c p P) := by
  have e := via_exact (LinearEquiv.refl ℂ (complete c (kernel (derivedMap u w q)) p D I))
    (fibreEquiv u M q c p P a b hf hM hp) (fibreEquiv u N q c p P a b hk hN hp)
    (completed D c p I (kernel.ι (derivedMap u w q))) (onMap u w q c p I)
    (kernel_exact D c p I (derivedMap u w q) b
      (grauert_on_support u a b hf hM q).1 (grauert_on_support u a b hk hN q).1)
  rw [via_system] at e
  exact e

theorem right :
    Function.Exact (system u w q c p P) (obstructionMap u w q c p P a b hk hN hp) := by
  have e := via_exact (fibreEquiv u M q c p P a b hf hM hp) (fibreEquiv u N q c p P a b hk hN hp)
    (LinearEquiv.refl ℂ (complete c (obstruction u w q) p D I))
    (onMap u w q c p I) (completed D c p I (cokernel.π (derivedMap u w q)))
    (cokernel_exact D c p I (derivedMap u w q) b (grauert_on_support u a b hk hN q).1)
  rw [via_system] at e
  exact e
end Oka.Grauert.FormalComparison
