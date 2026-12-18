module

public import Oka.AnalyticSpaceLerayComposition
public import Oka.AnalyticSpaceProjectionUniversal

/-! Transport of simultaneous representatives along a derived pairing that is invertible in every positive degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange


namespace LeraySplitting
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P)

section
variable {C D : Type*} [Category* C] [Category* D] {A B : C} {P L : D}

def transport (F : C ⥤ D) {a : A ⟶ B} {b : P ⟶ L} (s : SplitEpi a)
    (c : F.obj B ⟶ L) [IsIso c] (d : F.obj A ⟶ P) (w : F.map a ≫ c = d ≫ b) : SplitEpi b where
  section_ := inv c ≫ F.map s.section_ ≫ d
  id := by
    rw [Category.assoc,Category.assoc,← w,← F.map_comp_assoc,s.id,F.map_id,
      Category.id_comp,IsIso.inv_hom_id]
end

theorem tensor_cycles (q : ℕ) :
    ∃ d : Tensor.obj N ((image f 0).obj (syzygy M q)) ⟶ (image f 0).obj (syzygy P q),
      Tensor.map (𝟙 N) (classes f M q) ≫ Projection.derived f u v q = d ≫ classes f P q := by
  induction q generalizing M P with
  | zero =>
    refine ⟨Projection.derived f u v 0,?_⟩
    change Tensor.map (𝟙 N) (𝟙 ((image f 0).obj M)) ≫ _ =
      Projection.derived f u v 0 ≫ 𝟙 ((image f 0).obj P)
    rw [Tensor.map_id,Category.id_comp,Category.comp_id]
  | succ q ih =>
    obtain ⟨d,e⟩ := ih (Tensor.quotient v)
    refine ⟨d,?_⟩
    change Tensor.map (𝟙 N) (classes f (Q M) q ≫ Projection.δ f M q) ≫ _ =
      d ≫ classes f (Q P) q ≫ Projection.δ f P q
    have l : Tensor.map (𝟙 N) (classes f (Q M) q ≫ Projection.δ f M q) =
        Tensor.map (𝟙 N) (classes f (Q M) q) ≫ Tensor.map (𝟙 N) (Projection.δ f M q) := by
      rw [Tensor.map_comp,Category.id_comp]
    rw [l,Category.assoc,Projection.derived_step,← Category.assoc,e,Category.assoc]

theorem tensor_lifts (h : HasLifts f M) (e : ∀ q, IsIso (Projection.derived f u v (q+1))) :
    HasLifts f P := by
  intro q
  cases q with
  | zero =>
    rw [classes_zero]
    exact ⟨⟨𝟙 _,Category.id_comp _⟩⟩
  | succ q =>
    let _ := e q
    obtain ⟨d,l⟩ := tensor_cycles f u v (q+1)
    exact ⟨transport (Tensor.left N) (h (q+1)).some (Projection.derived f u v (q+1)) d l⟩

theorem tensor (h : HasLifts f M) (e : ∀ q, IsIso (Projection.arrow f N M (q+1))) :
    HasLifts f (Tensor.obj ((pull f).obj N) M) :=
  tensor_lifts f (Ringed.unit f.lift.σ N) (𝟙 _) h e
end LeraySplitting
end Oka.Grauert.AnalyticSpace
