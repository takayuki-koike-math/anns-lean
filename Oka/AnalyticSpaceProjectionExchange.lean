module

public import Oka.AnalyticSpaceProjectionRows

/-! The comparison for a commutative square with finite horizontal maps is an isomorphism for direct image coefficients. -/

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

abbrev exchange (q : ℕ) : (image f q).obj M ⟶ push k.lift.σ ((image g q).obj P) :=
  BaseSquare.derived (commutes c) v X.scalars W.scalars q

@[reassoc]
theorem exchange_step (q : ℕ) :
    δ f M q ≫ exchange c v (q+1) =
      exchange c (Ringed.quotient j.lift.σ X.scalars W.scalars v) q ≫
        (direct k.lift.σ).map (δ g P q) :=
  BaseSquare.derived_step (commutes c) v X.scalars W.scalars q

@[reassoc]
theorem exchange_natural (q : ℕ)
    {M' : SheafOfModules.{0} X.R} {P' : SheafOfModules.{0} W.R}
    (a : M ⟶ M') (b : P ⟶ P') (w : M' ⟶ push j.lift.σ P')
    (e : a ≫ w = v ≫ (direct j.lift.σ).map b) :
    (image f q).map a ≫ exchange c w q =
      exchange c v q ≫ (direct k.lift.σ).map ((image g q).map b) :=
  BaseSquare.derived_natural (commutes c) v X.scalars W.scalars q a b w e

theorem exchange_zero [IsIso v] : IsIso (exchange c v 0) := by
  let _ : IsIso (BaseSquare.forward (commutes c) P) :=
    (BaseSquare.exchange (commutes c) P).isIso_hom
  unfold exchange
  rw [BaseSquare.derived_zero,BaseSquare.zero,BaseSquare.plain]
  infer_instance

theorem exchange_iso (a : FiniteOver j.base) (b : FiniteOver k.base) [IsIso v] (q : ℕ) :
    IsIso (exchange c v q) := by
  induction q generalizing M P with
  | zero => exact exchange_zero c v
  | succ q ih =>
    let d := direct k.lift.σ
    let S := complex f M q
    let T := complex g P q
    let i := Ringed.discontinuous j.lift.σ X.scalars W.scalars v
    let r := Ringed.quotient j.lift.σ X.scalars W.scalars v
    let _ : Epi S.g := epic f M q
    let _ : Epi (T.map d).g := (FibreStalk.push_epi k.lift.σ Y.scalars Z.scalars
      (RingHom.ext k.constants) b T.g).mpr (epic g P q)
    let _ : IsIso i := discontinuous_iso j v a
    let _ : IsIso r := quotient_iso j v a
    let _ := ih i
    let _ := ih r
    exact last_iso S (T.map d) (push_exact k.lift.σ b T (exact g P q))
      (exchange c i q) (exchange c r q) (exchange c v (q+1))
      (exchange_natural c i q (out _) (out _) r
        (Ringed.quotient_comm j.lift.σ X.scalars W.scalars v)).symm
      (exchange_step c v q).symm
end Projection
end Oka.Grauert.AnalyticSpace
