module

public import Oka.FormalComparisonDefect
public import Oka.FormalComparisonCauchy
public import Oka.FormalLiftsPointTest

/-! The kernel of reduction to a finite-level cokernel is between powers of the ideal pulled back along the obstruction projection. Both estimates are uniform in degree. -/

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

include a hp
omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem of_power (n : ℕ) (v : E u q c p N)
    (h : InPower c p I (obstruction u w q) n (FormalLifts.projection u w q c p v)) :
    classOf u w q c p P a hp n v = 0 := by
  obtain ⟨x,hx,e⟩ := lift_equation D c p I (cokernel.π (derivedMap u w q)) n v h
  obtain ⟨z,hz⟩ := (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q))
    (v - x)).mp (by change morph c p (cokernel.π _) (v-x) = 0; rw [map_sub,e,sub_self])
  apply (class_zero u w q c p P a hp n v).mpr
  have hz' : pushMap u q c p w z = v - x := hz
  have k := LinearMap.mem_ker.mp (filtration_le u N q c p P a hp n hx)
  exact ⟨specialize u M q c p P a hp n z,
    by rw [← FormalLifts.natural,hz',map_sub,k,sub_zero]⟩

include b hf hM hk hN
theorem to_power (n : ℕ) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ q, ∀ v : E u q c p N, classOf u w q c p P a hp j v = 0 →
      InPower c p I (obstruction u w q) n (FormalLifts.projection u w q c p v) := by
  obtain ⟨k,hk⟩ := approximation u w c p P a b hf hM hk hN hp n
  refine ⟨k,fun j hj q v e => ?_⟩
  obtain ⟨x,hx⟩ := hk j hj q v ((class_zero u w q c p P a hp j v).mp e)
  have t := preserve c p I (cokernel.π (derivedMap u w q)) hx
  change InPower c p I _ n (morph c p _ (v - morph c p (derivedMap u w q) x)) at t
  rw [map_sub,zero_morph c (cokernel.condition (derivedMap u w q)),sub_zero] at t
  exact t
end Oka.Grauert.FormalComparison
