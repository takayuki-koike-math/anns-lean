module

public import Oka.LocalTopDetect
public import Oka.SupportFiniteLocus

/-! Relative dimension and the finite-support criterion on the real topological fibre, at any one positive order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)
variable (hp : P.closedAt D)
variable (hi : I ≤ maximal D p)


def LevelBound (n : ℕ) (Z : Set X) : Prop :=
  ∀ i > q, ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ Z → Coherent R N →
    Subsingleton (cohomology u N i c p P n)

include a b hf hp hi

theorem dimension_step {i : ℕ} (ht : AtMost u i p (moduleSupport M)) (n : ℕ)
    (N : SheafOfModules.{0} R) (hZ : moduleSupport N ⊆ moduleSupport M) (hN : Coherent R N) :
    Subsingleton (cohomology u N i c p P (n+1)) ↔ p ∉ moduleSupport (Parameter.image u N i) :=
  top_detects u N i c p P a b (hf.mono hZ) hp hi (AtMost.mono u i p ht hZ) hN n

theorem dimension_iff (n : ℕ) :
    AtMost u q p (moduleSupport M) ↔ LevelBound u q c p P (n+1) (moduleSupport M) := by
  constructor
  · intro h i hq N hZ hN
    have ht : AtMost u i p (moduleSupport M) := fun j hj => h j (hq.trans hj)
    exact (dimension_step u M c p P a b hf hp hi ht n N hZ hN).mpr (h i hq N hZ hN)
  intro h
  obtain ⟨m,hm⟩ := Adic.bounded u M p a b hf
  suffices ∀ d : ℕ, ∀ i > q, m < i+d →
      ∀ (N : SheafOfModules.{0} R), moduleSupport N ⊆ moduleSupport M → Coherent R N →
        p ∉ moduleSupport (Parameter.image u N i) from
    fun i hq => this (m+1) i hq (by omega)
  intro d
  induction d with
  | zero => exact fun i _ e => hm i e
  | succ d ih =>
    intro i hq he N hZ hN
    have ht : AtMost u i p (moduleSupport M) := fun j hj => ih j (hq.trans hj) (by omega)
    exact (dimension_step u M c p P a b hf hp hi ht n N hZ hN).mp (h i hq N hZ hN)

theorem finite_iff_level (hM : Coherent R M) (n : ℕ) :
    (moduleSupport M ∩ Fiber f p).Finite ↔ LevelBound u 0 c p P (n+1) (moduleSupport M) :=
  (SupportedFibres.dimension_zero u M p a b hf hM).trans
    (dimension_iff u M 0 c p P a b hf hp hi n)

theorem finite_change (hM : Coherent R M) (h : (moduleSupport M ∩ Fiber f p).Finite) (n : ℕ) :
    Function.Bijective (change u M q c p P a hp n) :=
  top_change u M q c p P a b hf hp hi
    (fun i hq => SupportedFibres.vanishing u M p a b hf h i (Nat.zero_le q |>.trans_lt hq))
    hM n

end Oka.Grauert.LocalAdic
