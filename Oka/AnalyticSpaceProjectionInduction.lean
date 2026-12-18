module

public import Oka.AnalyticSpaceProjectionDescent

/-! Simultaneous functoriality of all coefficient pairings after one dimension shift. -/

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

variable {q : ℕ} (S : System f q)

theorem shift_epi (N : SheafOfModules.{0} Y.R) (M : SheafOfModules.{0} X.R) (q : ℕ) :
    Epi (Tensor.map (𝟙 N) (δ f M q)) := by
  let _ : Epi (δ f M q) := epic f M q
  exact map_epi _ _

theorem shift_natural (m : M ⟶ M') (q : ℕ) :
    δ f M q ≫ (image f (q+1)).map m =
      (image f q).map (Godement.arrow X.scalars m).τ₃ ≫ δ f M' q :=
  BaseSquare.shift_natural (σ := f.lift.σ) X.scalars m q

theorem tensor_shift (a : N ⟶ N') (m : M ⟶ M') (q : ℕ) :
    Tensor.map (𝟙 N) (δ f M q) ≫ Tensor.map a ((image f (q+1)).map m) =
      Tensor.map a ((image f q).map (Godement.arrow X.scalars m).τ₃) ≫
        Tensor.map (𝟙 N') (δ f M' q) := by
  rw [map_comp,map_comp,Category.id_comp,Category.comp_id,shift_natural]

theorem lift_natural (a : N ⟶ N') (l : L ⟶ L') (m : M ⟶ M') (p : P ⟶ P')
    (w : N' ⟶ push f.lift.σ L') (b : Tensor.obj L' M' ⟶ P')
    (e : a ≫ w = u ≫ (direct f.lift.σ).map l) (d : Tensor.map l m ≫ b = v ≫ p) :
    Tensor.map a ((image f (q+1)).map m) ≫ lift f w b S =
      lift f u v S ≫ (image f (q+1)).map p := by
  let _ := shift_epi f N M q
  rw [← cancel_epi (Tensor.map (𝟙 N) (δ f M q)),← Category.assoc,tensor_shift,
    Category.assoc,lift_eq,lift_eq_assoc,← Category.assoc,
    S.natural u (quotient v) a l (Godement.arrow X.scalars m).τ₃
      (Godement.arrow X.scalars p).τ₃ w (quotient b) e (quotient_natural v l m p b d),
    Category.assoc,shift_natural]

def nextSystem : System f (q+1) where
  arrow u v := lift f u v S
  natural u v := lift_natural f u v S

def systems : ∀ q, System f q
  | 0 => start f
  | q+1 => nextSystem f (systems q)
end Projection
end Oka.Grauert.AnalyticSpace
