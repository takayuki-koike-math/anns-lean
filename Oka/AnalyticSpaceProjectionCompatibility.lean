module

public import Oka.AnalyticSpaceProjectionSquare

/-! In any commutative square multiplication and exchange agree in all degrees, before asking for any isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (c : j ≫ f = g ≫ k)
variable {M : SheafOfModules.{0} X.R} {P : SheafOfModules.{0} W.R}
variable (v : M ⟶ push j.lift.σ P)

@[reassoc]
theorem post {A : SheafOfModules.{0} Y.R} {B D H : SheafOfModules.{0} X.R}
    (u : A ⟶ push f.lift.σ B) (b : Tensor.obj B D ⟶ M) (r : M ⟶ H) (q : ℕ) :
    derived f u b q ≫ (image f q).map r = derived f u (b ≫ r) q := by
  have h := derived_natural f u b q (𝟙 A) (𝟙 B) (𝟙 D) r u (b ≫ r)
    (by rw [(direct f.lift.σ).map_id,Category.id_comp,Category.comp_id])
    (by rw [Tensor.map_id,Category.id_comp])
  rw [(image f q).map_id,Tensor.map_id,Category.id_comp] at h
  exact h.symm

theorem pre_exchange (q : ℕ) :
    exchange c v q = (image f q).map v ≫ exchange c (𝟙 (push j.lift.σ P)) q := by
  have h := exchange_natural c v q v (𝟙 P) (𝟙 (push j.lift.σ P))
    (by rw [(direct j.lift.σ).map_id])
  rw [(image g q).map_id,(direct k.lift.σ).map_id,Category.comp_id] at h
  exact h.symm

theorem compatible (q : ℕ) :
    derived f (algebra c) (multiply j v) q ≫ exchange c (𝟙 (push j.lift.σ P)) q =
      multiply k (exchange c v q) := by
  induction q generalizing M P with
  | zero => exact square_zero c v
  | succ q ih =>
    let d := ProperImage.directStructure k
    let _ := shift_epi f d M q
    rw [← cancel_epi (Tensor.map (𝟙 d) (δ f M q)),derived_step_assoc,
      exchange_step,← Category.assoc,pre_exchange,← Category.assoc,post,multiply_quotient,ih]
    exact (multiply_natural k _ (δ f M q) (δ g P q) _ (exchange_step c v q)).symm
end Projection
end Oka.Grauert.AnalyticSpace
