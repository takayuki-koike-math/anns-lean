module

public import Oka.AnalyticSpaceLerayTensor

/-! Representatives for a family pull back when its positive direct images satisfy the comparison isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange


namespace LeraySplitting
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (c : j ≫ f = g ≫ k)
variable {M : SheafOfModules.{0} X.R} {P : SheafOfModules.{0} W.R}
variable (v : M ⟶ push j.lift.σ P)

theorem exchange_cycles (q : ℕ) :
    ∃ d : (image f 0).obj (syzygy M q) ⟶ push k.lift.σ ((image g 0).obj (syzygy P q)),
      classes f M q ≫ Projection.exchange c v q =
        d ≫ (direct k.lift.σ).map (classes g P q) := by
  induction q generalizing M P with
  | zero =>
    refine ⟨Projection.exchange c v 0,?_⟩
    change 𝟙 ((image f 0).obj M) ≫ _ = Projection.exchange c v 0 ≫
      (direct k.lift.σ).map (𝟙 ((image g 0).obj P))
    rw [Category.id_comp,(direct k.lift.σ).map_id,Category.comp_id]
  | succ q ih =>
    obtain ⟨d,e⟩ := ih (Ringed.quotient j.lift.σ X.scalars W.scalars v)
    refine ⟨d,?_⟩
    change (classes f (Q M) q ≫ Projection.δ f M q) ≫ _ =
      d ≫ (direct k.lift.σ).map (classes g (Q P) q ≫ Projection.δ g P q)
    rw [Category.assoc,Projection.exchange_step,← Category.assoc,e,Category.assoc,
      (direct k.lift.σ).map_comp]

theorem exchange_lifts (h : HasLifts f M)
    (e : ∀ q, IsIso (Ringed.adjoint k.lift.σ (Projection.exchange c v (q+1)))) :
    HasLifts g P := by
  intro q
  cases q with
  | zero =>
    rw [classes_zero]
    exact ⟨⟨𝟙 _,Category.id_comp _⟩⟩
  | succ q =>
    let _ := e q
    obtain ⟨d,l⟩ := exchange_cycles c v (q+1)
    exact ⟨transport (pull k) (h (q+1)).some
      (Ringed.adjoint k.lift.σ (Projection.exchange c v (q+1))) (Ringed.adjoint k.lift.σ d)
      (Ringed.adjoint_natural k.lift.σ d _ _ _ l)⟩

theorem base (sq : IsPullback j g f k) (h : HasLifts f M)
    (e : ∀ q, IsIso (change sq (q+1) M)) :
    HasLifts g ((pull j).obj M) :=
  exchange_lifts sq.w (Ringed.unit j.lift.σ M) h e
end LeraySplitting
end Oka.Grauert.AnalyticSpace
