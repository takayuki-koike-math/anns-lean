module

public import Oka.AdicTopFibre
public import Oka.GrauertProperSupport

/-! The cohomological dimension at p on a fixed proper support can be tested on any one positive infinitesimal level. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hp : Only D l p) (hz : Vanishes D l p)


/-- Test all coherent coefficient sheaves with the given support bound. -/
def AtMost (Z : Set X) : Prop := ∀ i > q,
  ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ Z → Coherent R N →
    p ∉ moduleSupport (Parameter.image u N i)

def LevelAtMost (n : ℕ) (Z : Set X) : Prop := ∀ i > q,
  ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ Z → Coherent R N →
    Subsingleton (onLevel u N i c p l n)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem AtMost.upper {Z : Set X} (h : AtMost u q p Z) {i : ℕ} (hi : q ≤ i) :
    Upper u i p Z := h (i+1) (by omega)

include a b hf

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem bounded : ∃ m, AtMost u m p (moduleSupport M) := by
  obtain ⟨V,m,hv,h⟩ := grauert_support_vanishing u a b hf p
  exact ⟨m,fun j hj _ hZ hN => ZeroOn.le_off (h hZ hN j hj.le) hv⟩

include hp hz

/-- Descend one degree by right exactness and Nakayama. -/
theorem dimension_step {i : ℕ}
    (next : Upper u i p (moduleSupport M)) (n : ℕ)
    (N : SheafOfModules.{0} R) (hZ : moduleSupport N ⊆ moduleSupport M) (hN : Coherent R N) :
    Subsingleton (onLevel u N i c p l (n+1)) ↔
      p ∉ moduleSupport (Parameter.image u N i) :=
  top_detects u i c p a l hp next hZ hN b hz (grauert_on_support u a b (hf.mono hZ) hN i) n

theorem dimension_iff (n : ℕ) :
    AtMost u q p (moduleSupport M) ↔ LevelAtMost u q c p l (n+1) (moduleSupport M) := by
  constructor
  · intro h i hi N hZ hN
    exact (dimension_step u M c p l a b hf hp hz (AtMost.upper u q p h hi.le)
      n N hZ hN).mpr (h i hi N hZ hN)
  intro h
  obtain ⟨m,hm⟩ := bounded u M p a b hf
  suffices ∀ d : ℕ, ∀ i > q, m < i+d →
      ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ moduleSupport M → Coherent R N →
        p ∉ moduleSupport (Parameter.image u N i) from
    fun i hi => this (m+1) i hi (by omega)
  intro d
  induction d with
  | zero => exact fun i _ hi => hm i hi
  | succ d ih =>
    intro i hi e N hZ hN
    have hn : Upper u i p (moduleSupport M) := ih (i+1) (by omega) (by omega)
    exact (dimension_step u M c p l a b hf hp hz hn n N hZ hN).mp (h i hi N hZ hN)
end Oka.Grauert.Adic
