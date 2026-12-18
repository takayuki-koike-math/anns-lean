module

public import Oka.AnalyticSpaceProjectionZero

/-! The degree-by-degree descent of the pairing through the Godement connecting morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 115000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P)

structure System (f : X ⟶ Y) (q : ℕ) where
  arrow : ∀ {N : SheafOfModules.{0} Y.R} {L M P : SheafOfModules.{0} X.R},
    (N ⟶ push f.lift.σ L) → (Tensor.obj L M ⟶ P) →
      (Tensor.obj N ((image f q).obj M) ⟶ (image f q).obj P)
  natural : ∀ {N N' : SheafOfModules.{0} Y.R} {L L' M M' P P' : SheafOfModules.{0} X.R}
    (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P)
    (a : N ⟶ N') (l : L ⟶ L') (m : M ⟶ M') (p : P ⟶ P')
    (w : N' ⟶ push f.lift.σ L') (b : Tensor.obj L' M' ⟶ P'),
    a ≫ w = u ≫ (direct f.lift.σ).map l → Tensor.map l m ≫ b = v ≫ p →
    Tensor.map a ((image f q).map m) ≫ arrow w b = arrow u v ≫ (image f q).map p

def start : System f 0 where
  arrow := zero f
  natural := zero_natural f

variable {q : ℕ} (S : System f q)

abbrev δ (M : SheafOfModules.{0} X.R) (q : ℕ) :
    (image f q).obj (Q M) ⟶ (image f (q+1)).obj M :=
  BaseSquare.shift f.lift.σ X.scalars M q

def step : Tensor.obj N ((image f q).obj (Q M)) ⟶ (image f (q+1)).obj P :=
  S.arrow u (quotient v) ≫ δ f P q

theorem kills :
    Tensor.map (𝟙 N) ((image f q).map (out M)) ≫ step f u v S = 0 := by
  have e : 𝟙 N ≫ u = u ≫ (direct f.lift.σ).map (𝟙 L) := by simp
  have z : (image f q).map (out P) ≫ δ f P q = 0 :=
    ((Horseshoe.longExact (direct f.lift.σ) (Godement.row_exact X.scalars P)).last q).zero
  unfold step
  rw [← Category.assoc,S.natural u (Tensor.discontinuous v) (𝟙 N) (𝟙 L)
    (out M) (out P) u (quotient v) e (quotient_comm v),Category.assoc,z,comp_zero]

abbrev complex (M : SheafOfModules.{0} X.R) (q : ℕ) :=
  ShortComplex.mk ((image f q).map (out M)) (δ f M q)
    ((Horseshoe.longExact (direct f.lift.σ) (Godement.row_exact X.scalars M)).last q).zero

theorem exact (M : SheafOfModules.{0} X.R) (q : ℕ) : (complex f M q).Exact :=
  ((Horseshoe.longExact (direct f.lift.σ) (Godement.row_exact X.scalars M)).last q).exact

theorem epic (M : SheafOfModules.{0} X.R) (q : ℕ) : Epi (complex f M q).g :=
  BaseSquare.shift_epi (σ := f.lift.σ) X.scalars M q

def lift : Tensor.obj N ((image f (q+1)).obj M) ⟶ (image f (q+1)).obj P :=
  @Tensor.factor Y N ((image f (q+1)).obj P) (complex f M q) (exact f M q) (epic f M q)
    (step f u v S) (kills f u v S)

@[reassoc]
theorem lift_eq :
    Tensor.map (𝟙 N) (δ f M q) ≫ lift f u v S =
      S.arrow u (quotient v) ≫ δ f P q :=
  @Tensor.factor_eq Y N ((image f (q+1)).obj P) (complex f M q) (exact f M q) (epic f M q)
    (step f u v S) (kills f u v S)
end Projection
end Oka.Grauert.AnalyticSpace
