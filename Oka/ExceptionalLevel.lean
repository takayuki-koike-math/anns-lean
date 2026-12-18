module

public import Oka.ExceptionalFormal
public import Oka.LocalTopChange
public import Oka.LocalEstimates

/-! Finite order detection of each isolated derived-image stalk. In top degree the order can be taken to be the dimension of the stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

abbrev length (M : SheafOfModules.{0} R) (p : Y) :=
  Module.finrank ℂ (G c (Parameter.image u M q) p)

abbrev level (M : SheafOfModules.{0} R) (p : Y) (n : ℕ) :=
  ↥(LocalAdic.cohomology u M q c p (LocalAdic.coordinates D b p) n)

abbrev restriction (M : SheafOfModules.{0} R) (p : Y) (k n : ℕ) :=
  LocalAdic.transition u M q c p (LocalAdic.coordinates D b p) k n

include a b hf hM

theorem filtration_zero (hd : FiniteDimensional ℂ (G c (Parameter.image u M q) p))
    {n : ℕ} (hn : length u q c M p ≤ n) :
    LocalAdic.filtration u M q c p (StalkRing.maximal D p) n = ⊥ := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  have e := annihilation c (Parameter.image u M q) p D b (grauert_on_support u a b hf hM q).1 hd
  apply le_bot_iff.mp
  intro x hx
  change x ∈ (⊥ : Submodule (StalkRing.stalk S p) (G c (Parameter.image u M q) p))
  rw [← e]
  exact decreasing _ _ hn hx

theorem top_bijective (hd : FiniteDimensional ℂ (G c (Parameter.image u M q) p))
    (ht : CohomologicalDimension.relative M p a hf ≤ q)
    {n : ℕ} (hn : length u q c M p ≤ n) :
    Function.Bijective (LocalAdic.toLevel u M q c p a b n) := by
  have h := (CohomologicalDimension.relative_le u M q p a b hf).mp ht
  have hp := LocalAdic.coordinates_closed D b p
  refine ⟨?_,LocalAdic.top_lift u M q c p _ a b hf hp le_rfl h hM n⟩
  rw [← LinearMap.ker_eq_bot]
  exact (LocalAdic.top_kernel u M q c p _ a b hf hp le_rfl h hM n).trans
    (filtration_zero u q c a b hf hM hd hn)

theorem eventual_injective (hd : FiniteDimensional ℂ (G c (Parameter.image u M q) p)) :
    ∃ N : ℕ, ∀ n ≥ N, Function.Injective (LocalAdic.toLevel u M q c p a b n) := by
  let z := length u q c M p
  obtain ⟨r,h⟩ := LocalAdic.estimates u M c p _ a
    (LocalAdic.coordinates_closed D b p) b hf hM z
  refine ⟨r+z,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show z ≤ n by omega)
  rw [← LinearMap.ker_eq_bot]
  exact le_bot_iff.mp ((h k (by omega) q).1.trans
    (filtration_zero u q c a b hf hM hd (le_refl z)).le)

theorem eventual_range (p : Y) (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ j : ℕ,
      (restriction u j c b M p k n).range = (LocalAdic.toLevel u M j c p a b n).range := by
  obtain ⟨r,h⟩ := LocalAdic.estimates u M c p _ a
    (LocalAdic.coordinates_closed D b p) b hf hM n
  exact ⟨r,fun k hk j => (h k hk j).2⟩
end Oka.Grauert.Exceptional
