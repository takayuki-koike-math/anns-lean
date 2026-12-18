module

public import Oka.SupportTraceSections

/-! Surjectivity of the fibre boundary for a flasque middle term proper on its support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperSupport f M)

variable {C : ShortComplex (SheafOfModules.{0} R)}

theorem boundary_onto (e : C.ShortExact) (k : ProperSupport f C.X₂)
    (a : TopCat.Sheaf.IsFlasque (under C.X₂)) (n : ℕ) :
    Function.Surjective (fibreBoundary f p e n) := by
  intro x
  have hz := acyclic p C.X₂ k a n
  exact Sheaf.H.longSequence_exact₁ (CompactTrace.module_exact e (Fiber f p)) x (hz.elim _ _) rfl

include h in
theorem shift_onto (d : ℂ →+* Coeff R ⊤) (n : ℕ) :
    Function.Surjective (fibreBoundary f p (Godement.row_exact d M) n) :=
  boundary_onto p (Godement.row_exact d M) (Godement.proper_middle d h) (Godement.flasque d M) n
end Oka.Grauert.SupportTrace
