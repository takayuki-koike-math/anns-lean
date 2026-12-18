module

public import Oka.AnalyticSpaceProjectionInduction

/-! Derived pairings for arbitrary analytic modules, uniquely characterized by degree zero and compatibility with connecting maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P)

def derived (q : ℕ) : Tensor.obj N ((image f q).obj M) ⟶ (image f q).obj P :=
  (systems f q).arrow u v

@[reassoc]
theorem derived_natural (q : ℕ) (a : N ⟶ N') (l : L ⟶ L') (m : M ⟶ M') (p : P ⟶ P')
    (w : N' ⟶ push f.lift.σ L') (b : Tensor.obj L' M' ⟶ P')
    (e : a ≫ w = u ≫ (direct f.lift.σ).map l) (d : Tensor.map l m ≫ b = v ≫ p) :
    Tensor.map a ((image f q).map m) ≫ derived f w b q =
      derived f u v q ≫ (image f q).map p :=
  (systems f q).natural u v a l m p w b e d

theorem derived_zero : derived f u v 0 = zero f u v := rfl

@[reassoc]
theorem derived_step (q : ℕ) :
    Tensor.map (𝟙 N) (δ f M q) ≫ derived f u v (q+1) =
      derived f u (quotient v) q ≫ δ f P q :=
  lift_eq f u v (systems f q)

theorem unique
    (w : ∀ {A B : SheafOfModules.{0} X.R}, (Tensor.obj L A ⟶ B) → ∀ q : ℕ,
      Tensor.obj N ((image f q).obj A) ⟶ (image f q).obj B)
    (base : ∀ {A B} (b : Tensor.obj L A ⟶ B), w b 0 = zero f u b)
    (step : ∀ {A B} (b : Tensor.obj L A ⟶ B) (q : ℕ),
      Tensor.map (𝟙 N) (δ f A q) ≫ w b (q+1) = w (quotient b) q ≫ δ f B q)
    (q : ℕ) : w v q = derived f u v q := by
  induction q generalizing M P with
  | zero => exact base v
  | succ q ih =>
    let _ := shift_epi f N M q
    rw [← cancel_epi (Tensor.map (𝟙 N) (δ f M q)),step,derived_step,ih]
end Projection
end Oka.Grauert.AnalyticSpace
