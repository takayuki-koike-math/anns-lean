module

public import Oka.FormalComparisonDefectLimit

/-! In this geometric system, the cokernel of the map on limits is the limit of the ordinary finite-level cokernels. Both descriptions identify canonically with the completed coherent obstruction stalk. -/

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

include a b hf hM hk hN hp

theorem quotient_exact :
    Function.Exact (system u w q c p P) (toDefects u w q c p P) := by
  intro v
  apply Iff.trans _ (compatible_iff u w q c p P a b hf hM hk hN hp v).symm
  refine ⟨fun e n => (project_iff u w q c p P n _).mp
    (congrArg (fun z : defects u w q c p P => z.val n) e),fun h => ?_⟩
  exact Subtype.ext (funext fun n => (project_iff u w q c p P n _).mpr (h n))

def inverseQuotient (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hk : ProperSupport f N) (hN : Coherent R N) (hp : P.closedAt D) :
    (compatible u N q c p P ⧸ (system u w q c p P).range) ≃ₗ[ℂ] defects u w q c p P :=
  quotientIso _ _ (quotient_exact u w q c p P a b hf hM hk hN hp)
    (defects_onto u w q c p P a b hf hM hk hN hp)

def obstructionEquiv (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hk : ProperSupport f N) (hN : Coherent R N) (hp : P.closedAt D) :
    ↥(complete c (obstruction u w q) p D I) ≃ₗ[ℂ] defects u w q c p P :=
  (cokernelEquiv u w q c p P a b hf hM hk hN hp).symm.trans
    (inverseQuotient u w q c p P a b hf hM hk hN hp)

theorem inverseQuotient_mk (x : compatible u N q c p P) :
    inverseQuotient u w q c p P a b hf hM hk hN hp (Submodule.Quotient.mk x) =
      toDefects u w q c p P x :=
  quotientIso_mk _ _ _ _ _

theorem obstruction_into (v : E u q c p N) (n : ℕ) :
    (obstructionEquiv u w q c p P a b hf hM hk hN hp
      (into c (obstruction u w q) p D I (FormalLifts.projection u w q c p v))).val n =
      classOf u w q c p P a hp n v := by
  unfold FormalLifts.projection
  rw [← cokernel_into u w q c p P a b hf hM hk hN hp,obstructionEquiv,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,inverseQuotient_mk]
  exact congrArg (project u w q c p P n) (onFibre_into u N q c p P a hp v n)
end Oka.Grauert.FormalComparison
