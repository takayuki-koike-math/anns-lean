module

public import Oka.LerayBoundaryRepresentatives
public import Oka.LerayBoundaryShifts

/-! Behavior of the original Leray edge on connecting morphisms for any short exact sequence, with the cochain sign made explicit. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

open Horseshoe

theorem twisted (q : ℕ) (x : (under C.X₃).H q) :
    action (connecting (direct σ) T q) ⊤ (Leray.edge σ C.X₃ q x) =
      sign (q+1) (Leray.edge σ C.X₁ (q+1) (vert e q x)) := by
  obtain ⟨x,rfl⟩ := compute_onto J q x
  rw [Leray.edge_compute,representative,← Leray.edge_compute,compute_lift e,sign_map]

theorem formula (q : ℕ) (x : (under C.X₃).H q) :
    action ((longExact (direct σ) e).connecting q) ⊤ (Leray.edge σ C.X₃ q x) =
      sign (q+1) (Leray.edge σ C.X₁ (q+1) (vert e q x)) :=
  twisted e (Classical.choice (twist e (injectiveResolution _) (injectiveResolution _))) σ q x

def edge (M : SheafOfModules.{0} R) (q : ℕ) :
    (under M).H q →+ Sec (Leray.imageSheaf σ M q) ⊤ :=
  (normalize q).comp (Leray.edge σ M q)

theorem edge_apply (M : SheafOfModules.{0} R) (q : ℕ) (x : (under M).H q) :
    edge σ M q x = normalize q (Leray.edge σ M q x) := rfl

theorem connecting_edge (q : ℕ) (x : (under C.X₃).H q) :
    action ((longExact (direct σ) e).connecting q) ⊤ (edge σ C.X₃ q x) =
      edge σ C.X₁ (q+1) (vert e q x) := by
  rw [edge_apply,edge_apply]
  refine (normalize_map (action ((longExact (direct σ) e).connecting q) ⊤).toAddMonoidHom q (Leray.edge σ C.X₃ q x)).trans ?_
  change normalize q (action ((longExact (direct σ) e).connecting q) ⊤ (Leray.edge σ C.X₃ q x)) = _
  rw [formula]
  rfl
end Oka.Grauert.LerayBoundary
