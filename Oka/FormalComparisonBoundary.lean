module

public import Oka.FormalComparisonPair

/-! The boundary homomorphism on compatible fibre classes is obtained from the canonical long exact sequence of higher direct images by completion. Only the middle support must be proper. -/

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

section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [SecondCountableTopology Y]
include h k
theorem left_proper : ProperSupport f C.X₁ := by
  apply k.mono
  apply support_le
  intro U i t
  apply Cech.inj h.mono_f U
  rw [map_zero]
  exact zero_off C.X₂ i _

theorem right_proper : ProperSupport f C.X₃ :=
  let _ := h.epi_g
  k.mono (Parameter.epi_support C.X₂ C.g)
end

def boundary (a : Atlas A) (b : Atlas B) (hp : P.closedAt D)
    (h : C.ShortExact) (k : ProperSupport f C.X₂) (l : Coherent R C.X₁) (r : Coherent R C.X₃) :
    compatible u C.X₃ q c p P →ₗ[ℂ] compatible u C.X₁ (q+1) c p P :=
  via (fibreEquiv u C.X₃ q c p P a b (right_proper h k) r hp)
    (fibreEquiv u C.X₁ (q+1) c p P a b (left_proper h k) l hp)
    (completed D c p I ((Horseshoe.longExact (direct u.σ) h).connecting q))

include a b hp h k l r

theorem boundary_apply (x : completion u C.X₃ q c p I) :
    boundary u q c p P a b hp h k l r (onFibre u C.X₃ q c p P a hp x) =
    onFibre u C.X₁ (q+1) c p P a hp
      (completed D c p I ((Horseshoe.longExact (direct u.σ) h).connecting q) x) :=
  via_apply (fibreEquiv u C.X₃ q c p P a b (right_proper h k) r hp)
    (fibreEquiv u C.X₁ (q+1) c p P a b (left_proper h k) l hp) _ x

theorem boundary_into (v : E u q c p C.X₃) (n : ℕ) :
    (boundary u q c p P a b hp h k l r
      (onFibre u C.X₃ q c p P a hp (toCompletion u C.X₃ q c p I v))).val n =
      specialize u C.X₁ (q+1) c p P a hp n
        (morph c p ((Horseshoe.longExact (direct u.σ) h).connecting q) v) := by
  rw [boundary_apply,toCompletion,completed_into]
  exact onFibre_into _ _ _ _ _ _ _ _ _ _
end Oka.Grauert.FormalComparison
