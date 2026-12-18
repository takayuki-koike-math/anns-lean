module

public import Oka.FormalComparisonNatural
public import Oka.FormalComparisonReduction
public import Oka.FormalLiftsGlobal

/-! For a fixed formal target, solutions at all separate orders yield a solution in the completed module itself. The separate solutions need not be compatible. -/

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

def Solvable (z : compatible u N q c p P) (n : ℕ) : Prop :=
  ∃ x, level u w q c p P n x = z.val n

include a b hf hM hk hN hp

theorem approximate (n : ℕ) :
    ∃ r : ℕ, ∀ j ≥ r, ∀ (q : ℕ) (z : completion u N q c p I),
      Solvable u w q c p P (onFibre u N q c p P a hp z) j →
        ∃ x, Represents D c p I (Parameter.image u N q) z n (pushMap u q c p w x) := by
  obtain ⟨r,h⟩ := approximation u w c p P a b hf hM hk hN hp n
  refine ⟨max r n,fun j hj q z e => ?_⟩
  obtain ⟨v,hv⟩ := represents D c p I (K := Parameter.image u N q) (z := z) j
  unfold Solvable at e
  rw [on_rep u N q c p P a hp hv] at e
  obtain ⟨x,hx⟩ := h j ((le_max_left _ _).trans hj) q v e
  exact ⟨x,(rep_change D c p I (rep_mono D c p I hv ((le_max_right _ _).trans hj))).mpr hx⟩

theorem complete_iff (z : completion u N q c p I) :
    (∃ x, onMap u w q c p I x = z) ↔
      ∀ n, ∃ j ≥ n, Solvable u w q c p P (onFibre u N q c p P a hp z) j := by
  constructor
  · rintro ⟨x,rfl⟩ n
    rw [natural]
    exact ⟨n,le_rfl,(onFibre u M q c p P a hp x).val n,rfl⟩
  · intro e
    apply (vanish_iff D c p I (derivedMap u w q) z (grauert_on_support u a b hk hN q).1 b).mpr
    intro n
    obtain ⟨r,h⟩ := approximate u w c p P a b hf hM hk hN hp n
    obtain ⟨j,hj,k⟩ := e r
    exact h j hj q z k

theorem compatible_iff (z : compatible u N q c p P) :
    (∃ x, system u w q c p P x = z) ↔ ∀ n, Solvable u w q c p P z n := by
  refine ⟨?_,fun e => ?_⟩
  · rintro ⟨x,rfl⟩ n
    exact ⟨x.val n,rfl⟩
  obtain ⟨v,rfl⟩ := (fibre_formal_functions u N q c p P a b hk hN hp).surjective z
  obtain ⟨x,rfl⟩ := (complete_iff u w q c p P a b hf hM hk hN hp v).mpr
    (fun n => ⟨n,le_rfl,e n⟩)
  exact ⟨_,(natural u w q c p P a hp x).symm⟩

theorem compatible_cofinal (z : compatible u N q c p P) :
    (∃ x, system u w q c p P x = z) ↔ ∀ n, ∃ j ≥ n, Solvable u w q c p P z j := by
  refine ⟨fun h n =>
    ⟨n,le_rfl,(compatible_iff u w q c p P a b hf hM hk hN hp z).mp h n⟩,fun e => ?_⟩
  obtain ⟨v,rfl⟩ := (fibre_formal_functions u N q c p P a b hk hN hp).surjective z
  obtain ⟨x,rfl⟩ := (complete_iff u w q c p P a b hf hM hk hN hp v).mpr e
  exact ⟨_,(natural u w q c p P a hp x).symm⟩
end Oka.Grauert.FormalComparison
