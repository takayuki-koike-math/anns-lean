module

public import Oka.FormalComparisonBoundary

/-! The long exact sequence of inverse limits of ordinary cohomology on the thickened fibres. Levelwise quotients are allowed to fail left exactness. -/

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

include a b hp h k l m r

theorem first :
    Function.Exact (boundary u q c p P a b hp h k l r) (system u C.f (q+1) c p P) := by
  let H := Horseshoe.longExact (direct u.σ) h
  have t := pair D c p I (H.connecting q) (derivedMap u C.f (q+1)) b (H.first q)
    (grauert_on_support u a b (left_proper h k) l (q+1)).1 (grauert_on_support u a b k m (q+1)).1
  rw [← via_system u C.f (q+1) c p P a b (left_proper h k) l k m hp]
  exact via_exact _ _ _ _ _ t

theorem between :
    Function.Exact (system u C.f q c p P) (system u C.g q c p P) := by
  let H := Horseshoe.longExact (direct u.σ) h
  have t := pair D c p I (derivedMap u C.f q) (derivedMap u C.g q) b (H.middle q)
    (grauert_on_support u a b k m q).1 (grauert_on_support u a b (right_proper h k) r q).1
  rw [← via_system u C.f q c p P a b (left_proper h k) l k m hp,
    ← via_system u C.g q c p P a b k m (right_proper h k) r hp]
  exact via_exact _ _ _ _ _ t

theorem last :
    Function.Exact (system u C.g q c p P) (boundary u q c p P a b hp h k l r) := by
  let H := Horseshoe.longExact (direct u.σ) h
  have t := pair D c p I (derivedMap u C.g q) (H.connecting q) b (H.last q)
    (grauert_on_support u a b (right_proper h k) r q).1
    (grauert_on_support u a b (left_proper h k) l (q+1)).1
  rw [← via_system u C.g q c p P a b k m (right_proper h k) r hp]
  exact via_exact _ _ _ _ _ t

theorem long_exact :
    (∀ j, Function.Exact (system u C.f j c p P) (system u C.g j c p P)) ∧
    (∀ j, Function.Exact (system u C.g j c p P) (boundary u j c p P a b hp h k l r)) ∧
    (∀ j, Function.Exact (boundary u j c p P a b hp h k l r) (system u C.f (j+1) c p P)) :=
  ⟨fun j => between u j c p P a b hp h k l m r,
   fun j => last u j c p P a b hp h k l m r,
   fun j => first u j c p P a b hp h k l m r⟩
end Oka.Grauert.FormalComparison
