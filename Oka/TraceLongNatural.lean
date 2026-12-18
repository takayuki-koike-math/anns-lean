module

public import Oka.TraceLongInitial

/-! Naturality of the boundary for morphisms of short exact sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)
variable (k : ProperSupport f C.X₂) (h₁ : Coherent R C.X₁) (h₂ : Coherent R C.X₂) (h₃ : Coherent R C.X₃)
variable {P Q : Ideals S} (l : Local P)

variable (h' : C'.ShortExact) (k' : ProperSupport f C'.X₂)
variable (h₁' : Coherent R C'.X₁) (h₃' : Coherent R C'.X₃) (α : C ⟶ C')

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem delta_natural :
    (TraceTower.induced u.σ p (q+1) α.τ₁).comp (delta u q p h) =
      (delta u q p h').comp (TraceTower.induced u.σ p q α.τ₃) := by
  apply LinearMap.ext
  intro x
  exact (fibreBoundary_natural f p h h' q α x).symm

theorem natural (x : threads u q p d C.X₃ l) :
    TraceTower.map u (q+1) p d α.τ₁ l l le_rfl
        (boundary u q c p d a b h k h₁ h₃ l x) =
      boundary u q c p d a b h' k' h₁' h₃' l (TraceTower.map u q p d α.τ₃ l l le_rfl x) := by
  rw [← lift_coefficient u c p d a b (SupportTrace.first h k) h₁ l (SupportTrace.first h' k') h₁',
    ← lift_coefficient u c p d a b (SupportTrace.last h k) h₃ l (SupportTrace.last h' k') h₃']
  unfold boundary
  rw [lift_comp,lift_comp,delta_natural]
end Oka.Grauert.TraceLong
