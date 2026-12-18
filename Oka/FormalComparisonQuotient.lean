module

public import Oka.FormalComparisonKernel

/-! Canonical isomorphisms for the two defects of an inverse-limit map. The connecting obstruction agrees with the ordinary cokernel projection on germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
section
variable {U V W U' V' W' : Type}
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
variable [Module ℂ U] [Module ℂ V] [Module ℂ W]
variable [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
variable (v : U →ₗ[ℂ] V) (w : V →ₗ[ℂ] W)

theorem range_ker (h : Function.Exact v w) : v.range = w.ker :=
  Submodule.ext fun x => (h x).symm

def quotientIso (h : Function.Exact v w) (e : Function.Surjective w) :
    (V ⧸ v.range) ≃ₗ[ℂ] W :=
  (Submodule.quotEquivOfEq _ _ (range_ker v w h)).trans (w.quotKerEquivOfSurjective e)

theorem quotientIso_mk (h : Function.Exact v w) (e : Function.Surjective w) (x : V) :
    quotientIso v w h e (Submodule.Quotient.mk x) = w x := by
  rw [quotientIso,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl

def kerIso (h : Function.Exact v w) (e : Function.Injective v) :
    U ≃ₗ[ℂ] w.ker :=
  (LinearEquiv.ofInjective v e).trans (LinearEquiv.ofEq _ _ (range_ker v w h))

end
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

include a b hf hM hk hN hp

def kernelEquiv (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hk : ProperSupport f N) (hN : Coherent R N) (hp : P.closedAt D) :
    ↥(complete c (kernel (derivedMap u w q)) p D I) ≃ₗ[ℂ] (system u w q c p P).ker :=
  kerIso _ _ (left u w q c p P a b hf hM hk hN hp)
    (include_injective u w q c p P a b hf hM hp)

def cokernelEquiv (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hk : ProperSupport f N) (hN : Coherent R N) (hp : P.closedAt D) :
    (compatible u N q c p P ⧸ (system u w q c p P).range) ≃ₗ[ℂ]
      ↥(complete c (obstruction u w q) p D I) :=
  quotientIso _ _ (right u w q c p P a b hf hM hk hN hp)
    (obstruction_surjective u w q c p P a b hk hN hp)

omit hf hM in
theorem obstruction_on (x : completion u N q c p I) :
    obstructionMap u w q c p P a b hk hN hp (onFibre u N q c p P a hp x) =
      completed D c p I (cokernel.π (derivedMap u w q)) x := by
  let e := fibreEquiv u N q c p P a b hk hN hp
  exact congrArg (completed D c p I (cokernel.π (derivedMap u w q))) (e.symm_apply_apply x)

theorem cokernel_into (v : E u q c p N) :
    cokernelEquiv u w q c p P a b hf hM hk hN hp
      (Submodule.Quotient.mk (onFibre u N q c p P a hp (toCompletion u N q c p I v))) =
    into c (obstruction u w q) p D I (morph c p (cokernel.π (derivedMap u w q)) v) := by
  rw [cokernelEquiv,quotientIso_mk,obstruction_on]
  exact completed_into D c p I _ v
end Oka.Grauert.FormalComparison
