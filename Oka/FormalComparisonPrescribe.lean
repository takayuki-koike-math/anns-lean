module

public import Oka.FormalComparisonStrong

/-! An arbitrary solution at a sufficiently deep order of a solvable formal equation can be preserved to a prescribed lower order in a compatible solution. An equation from a germ also has actual solutions with the prescribed reductions. -/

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

theorem prescribe (n : ℕ) :
    ∃ r ≥ n, ∀ k ≥ r, ∀ q, ∀ le : n ≤ k, ∀ z : compatible u N q c p P,
      (∀ i, Solvable u w q c p P z i) → ∀ y : cohomology u M q c p P k,
      level u w q c p P k y = z.val k →
        ∃ x, system u w q c p P x = z ∧ x.val n = lower u M q c p P le y := by
  obtain ⟨r,hr,e⟩ := relations u w c p P a b hf hM hk hN hp n
  refine ⟨r,hr,?_⟩
  intro k h q le z hz y hy
  obtain ⟨t,rfl⟩ := (compatible_iff u w q c p P a b hf hM hk hN hp z).mpr hz
  obtain ⟨v,hv,hv'⟩ := e k h q le (y - t.val k) (by rw [map_sub,hy]; exact sub_self _)
  refine ⟨onFibre u M q c p P a hp (toCompletion u M q c p I v) + t,?_,?_⟩
  · rw [map_add,formal_into,hv,map_zero,map_zero,zero_add]
  · change (onFibre u M q c p P a hp (toCompletion u M q c p I v)).val n + t.val n = _
    rw [onFibre_into,hv',map_sub,lower_family,sub_add_cancel]

theorem algebraize (hi : I ≠ ⊤) (v : E u q c p N) (x : compatible u M q c p P)
    (h : system u w q c p P x = onFibre u N q c p P a hp (toCompletion u N q c p I v))
    (n : ℕ) :
    ∃ y, pushMap u q c p w y = v ∧ specialize u M q c p P a hp n y = x.val n := by
  have hx (k : ℕ) : level u w q c p P k (x.val k) =
      specialize u N q c p P a hp k v :=
    (congrArg (fun z : compatible u N q c p P => z.val k) h).trans
      (onFibre_into u N q c p P a hp v k)
  have e := (FormalLifts.local_iff u w q c p P a b hf hM hk hN hp hi v).mpr
    (fun k => ⟨x.val k,hx k⟩)
  obtain ⟨r,hr,j⟩ := strong u w c p P a b hf hM hk hN hp n
  obtain ⟨y,hy,t⟩ := j r le_rfl q hr v e _ (hx r)
  exact ⟨y,hy,t.trans (lower_family u M q c p P x hr)⟩
end Oka.Grauert.FormalComparison
