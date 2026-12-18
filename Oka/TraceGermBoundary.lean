module

public import Oka.TraceGermModule

/-! Connecting maps are linear for the intrinsic stalk action, even without properness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (q : ℕ)

variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)

theorem delta_smul (z : StalkRing.stalk S p) (x : target f p C.X₃ q) :
    let _ := moduleAt σ p C.X₃ q
    let _ := moduleAt σ p C.X₁ (q+1)
    fibreBoundary f p e q (z • x) = z • fibreBoundary f p e q x := by
  let _ := moduleAt σ p C.X₃ q
  let _ := moduleAt σ p C.X₁ (q+1)
  obtain ⟨U,_,hu,a,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
  refine (congrArg (fibreBoundary f p e q) (germ_smul σ p C.X₃ q hu a x)).trans ?_
  exact (TraceScalar.delta (contained p f hu) (pull σ U a) e q x).trans
    (germ_smul σ p C.X₁ (q+1) hu a _).symm

def delta :
    let _ := moduleAt σ p C.X₃ q
    let _ := moduleAt σ p C.X₁ (q+1)
    target f p C.X₃ q →ₗ[StalkRing.stalk S p] target f p C.X₁ (q+1) := by
  let _ := moduleAt σ p C.X₃ q
  let _ := moduleAt σ p C.X₁ (q+1)
  exact { fibreBoundary f p e q with map_smul' := delta_smul σ p q e }
end Oka.Grauert.TraceGerm
