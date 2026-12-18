module

public import Oka.FormalComparisonDefect

/-! The image of a deep transition on finite-level cokernels is exactly the image of genuine germs and of compatible families. Only the target estimates are needed for stabilization. -/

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
theorem extend_class (n : ℕ) {x : defect u w q c p P n}
    (h : x ∈ (classOf u w q c p P a hp n).range) :
    ∃ z : defects u w q c p P, z.val n = x := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨toDefects u w q c p P
    (onFibre u N q c p P a hp (toCompletion u N q c p I v)),?_⟩
  exact congrArg (project u w q c p P n) (onFibre_into u N q c p P a hp v n)

include b hk hN

theorem stable (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q, (defectArrows u w q c p P k n).range =
      (classOf u w q c p P a hp n).range := by
  obtain ⟨r,e⟩ := estimates u N c p P a hp b hk hN n
  refine ⟨r,fun k h q => le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hy : transition u N q c p P k n y ∈ (specialize u N q c p P a hp n).range := by
      rw [← (e k h q).2]
      exact ⟨y,rfl⟩
    obtain ⟨v,hv⟩ := hy
    exact ⟨v,congrArg (project u w q c p P n) hv⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := extend_class u w q c p P a hp n hx
    exact ⟨_,z.property k n⟩

theorem represent_defect (z : defects u w q c p P) (n : ℕ) :
    ∃ v : E u q c p N, classOf u w q c p P a hp n v = z.val n := by
  obtain ⟨k,h⟩ := stable u w c p P a b hk hN hp n
  change z.val n ∈ (classOf u w q c p P a hp n).range
  rw [← h k le_rfl q]
  exact ⟨_,z.property k n⟩
end Oka.Grauert.FormalComparison
