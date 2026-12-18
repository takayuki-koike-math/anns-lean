module

public import Oka.AnalyticSpaceProjectionDerived
public import Oka.AnalyticSpaceBaseModules

/-! Canonical projection morphism for all degrees, natural in both coherent or arbitrary module arguments. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}

variable (N M)

def ordinary : Tensor.obj N (push f.lift.σ M) ⟶
    push f.lift.σ (Tensor.obj ((pull f).obj N) M) :=
  plain f (Ringed.unit f.lift.σ N) (𝟙 (Tensor.obj ((pull f).obj N) M))

def arrow (q : ℕ) : Tensor.obj N ((image f q).obj M) ⟶
    (image f q).obj (Tensor.obj ((pull f).obj N) M) :=
  derived f (Ringed.unit f.lift.σ N) (𝟙 (Tensor.obj ((pull f).obj N) M)) q

theorem ordinary_pair (s : Sec N U) (t : Sec (push f.lift.σ M) U) :
    upstairs f.lift.σ _ U (action (ordinary f N M) U (pair s t)) =
      pair (upstairs f.lift.σ _ U (action (Ringed.unit f.lift.σ N) U s))
        (upstairs f.lift.σ M U t) := by
  unfold ordinary
  rw [plain_pair]
  rfl

theorem arrow_zero :
    arrow f N M 0 = Tensor.map (𝟙 N) (Grauert.zeroth f.lift.σ M).hom ≫ ordinary f N M ≫
      (Grauert.zeroth f.lift.σ (Tensor.obj ((pull f).obj N) M)).inv := rfl

variable {N M}

@[reassoc]
theorem natural (q : ℕ) (a : N ⟶ N') (m : M ⟶ M') :
    Tensor.map a ((image f q).map m) ≫ arrow f N' M' q =
      arrow f N M q ≫ (image f q).map (Tensor.map ((pull f).map a) m) :=
  derived_natural f _ _ q a ((pull f).map a) m _ _ _
    (Ringed.unit_natural f.lift.σ a).symm ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem factorization (q : ℕ) (u : N ⟶ push f.lift.σ L) (v : Tensor.obj L M ⟶ P) :
    derived f u v q = arrow f N M q ≫
      (image f q).map (Tensor.map (Ringed.adjoint f.lift.σ u) (𝟙 M) ≫ v) := by
  let t := Tensor.obj ((pull f).obj N) M
  have e : 𝟙 N ≫ u = Ringed.unit f.lift.σ N ≫
      (direct f.lift.σ).map (Ringed.adjoint f.lift.σ u) :=
    (Category.id_comp _).trans (Ringed.triangle f.lift.σ u).symm
  have h := derived_natural f (Ringed.unit f.lift.σ N) (𝟙 t) q (𝟙 N)
    (Ringed.adjoint f.lift.σ u) (𝟙 M) (Tensor.map (Ringed.adjoint f.lift.σ u) (𝟙 M) ≫ v)
    u v e (Category.id_comp _).symm
  rw [(image f q).map_id,Tensor.map_id,Category.id_comp] at h
  exact h
end Projection
end Oka.Grauert.AnalyticSpace
