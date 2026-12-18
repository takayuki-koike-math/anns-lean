module

public import Oka.FormalComparisonDefectStable
public import Oka.FormalComparisonSandwich

/-! The Cauchy class of arbitrary germ representatives of compatible cokernel elements lifts to the target completion. -/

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

theorem cauchy (z : defects u w q c p P) (x : ℕ → E u q c p N)
    (h : ∀ i, classOf u w q c p P a hp i (x i) = z.val i) (n : ℕ) :
    ∃ r, ∀ i ≥ r, ∀ j ≥ r, InPower c p I (obstruction u w q) n
      (FormalLifts.projection u w q c p (x i) - FormalLifts.projection u w q c p (x j)) := by
  obtain ⟨r,e⟩ := to_power u w c p P a b hf hM hk hN hp n
  refine ⟨r,fun i hi j hj => ?_⟩
  rw [← map_sub]
  apply e r le_rfl q
  rw [map_sub,← descend_class u w q c p P a hp hi,← descend_class u w q c p P a hp hj,
    h,h,descend_defect,descend_defect,sub_self]

theorem defects_onto : Function.Surjective (toDefects u w q c p P) := by
  intro z
  choose x hx using represent_defect u w q c p P a b hk hN hp z
  obtain ⟨y,hy⟩ := FormalComparison.realize D c p I
    (fun j => FormalLifts.projection u w q c p (x j))
    (cauchy u w q c p P a b hf hM hk hN hp z x hx)
  obtain ⟨t,rfl⟩ := FormalComparison.onto D c p I (cokernel.π (derivedMap u w q)) y
  refine ⟨onFibre u N q c p P a hp t,Subtype.ext ?_⟩
  funext n
  obtain ⟨v,hv⟩ := represents D c p I (K := Parameter.image u N q) (z := t) n
  obtain ⟨r,hr⟩ := hy n
  let j := max r n
  have lj : n ≤ j := le_max_right _ _
  have e := (rep_change D c p I (map_rep D c p I (cokernel.π (derivedMap u w q)) hv)).mp
    (hr j (le_max_left _ _))
  have k : InPower c p I (obstruction u w q) n (FormalLifts.projection u w q c p (v-x j)) := by
    rw [map_sub]
    exact e
  have hv' := of_power u w q c p P a hp n (v-x j) k
  rw [map_sub,sub_eq_zero] at hv'
  refine (congrArg (project u w q c p P n) (on_rep u N q c p P a hp hv)).trans (hv'.trans ?_)
  rw [← descend_class u w q c p P a hp lj,hx,descend_defect]
end Oka.Grauert.FormalComparison
