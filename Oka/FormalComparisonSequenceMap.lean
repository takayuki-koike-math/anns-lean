module

public import Oka.FormalComparisonSequence
public import Oka.ParameterZeroth

/-! The long exact sequence starts with zero and its connecting morphisms commute with maps of short exact sequences. -/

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
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hp : P.closedAt D)
variable {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)
variable (k : ProperSupport f C.X₂) (l : Coherent R C.X₁) (m : Coherent R C.X₂) (r : Coherent R C.X₃)

include a b hp h k l
include m in
theorem start : Function.Injective (system u C.f 0 c p P) := by
  have i : Mono (derivedMap u C.f 0) :=
    Canonical.zeroth_mono C.f u.σ (Parameter.push_mono u _ h.mono_f)
  rw [← via_system u C.f 0 c p P a b (left_proper h k) l k m hp]
  exact via_inj _ _ _ (FormalComparison.injective D c p I (derivedMap u C.f 0) b
    (grauert_on_support u a b k m 0).1)

include r
variable {C' : ShortComplex (SheafOfModules.{0} R)} (α : C ⟶ C')
variable (h' : C'.ShortExact) (k' : ProperSupport f C'.X₂) (l' : Coherent R C'.X₁)
variable (r' : Coherent R C'.X₃)
include h' k' l' r'

theorem boundary_natural (z : compatible u C.X₃ q c p P) :
    system u α.τ₁ (q+1) c p P (boundary u q c p P a b hp h k l r z) =
      boundary u q c p P a b hp h' k' l' r' (system u α.τ₃ q c p P z) := by
  obtain ⟨x,rfl⟩ := (fibre_formal_functions u C.X₃ q c p P a b (right_proper h k) r hp).surjective z
  rw [boundary_apply,← FormalComparison.natural,← FormalComparison.natural,boundary_apply]
  exact congrArg (onFibre u C'.X₁ (q+1) c p P a hp)
    (square D c p I ((Horseshoe.longExact (direct u.σ) h).connecting q)
      (derivedMap u α.τ₁ (q+1)) (Horseshoe.longExact_natural α (direct u.σ) h h' q) x)
end Oka.Grauert.FormalComparison
