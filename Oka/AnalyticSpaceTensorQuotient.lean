module

public import Oka.AnalyticSpaceTensorGodement

/-! A bilinear pairing acts naturally on a Godement row in the second argument, including its quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

variable (v : obj M N ⟶ P)

def discontinuous :
    obj M (Godement.sheaf X.scalars N) ⟶ Godement.sheaf X.scalars P :=
  family M N ≫ Godement.map X.scalars v

@[reassoc]
theorem insert :
    map (𝟙 M) (Godement.insert X.scalars N) ≫ discontinuous v =
      v ≫ Godement.insert X.scalars P := by
  unfold discontinuous
  rw [family_insert_assoc,Godement.natural]

@[reassoc]
theorem discontinuous_natural (a : M ⟶ M') (b : N ⟶ N') (c : P ⟶ L)
    (w : obj M' N' ⟶ L) (e : map a b ≫ w = v ≫ c) :
    map a (Godement.map X.scalars b) ≫ discontinuous w =
      discontinuous v ≫ Godement.map X.scalars c := by
  unfold discontinuous
  rw [family_natural_assoc,Category.assoc]
  exact congrArg (fun m => family M N ≫ m)
    (((Godement.functor X.scalars).map_comp (map a b) w).symm.trans
      ((congrArg (fun k => (Godement.functor X.scalars).map k) e).trans
        ((Godement.functor X.scalars).map_comp v c)))

abbrev Q (M : SheafOfModules.{0} X.R) := (Godement.row X.scalars M).X₃

abbrev out (M : SheafOfModules.{0} X.R) := (Godement.row X.scalars M).g

def quotient : obj M (Q N) ⟶ Q P :=
  let _ := (Godement.row_exact X.scalars N).epi_g
  factor (Godement.row_exact X.scalars N).exact (discontinuous v ≫ out P) (by
    change map (𝟙 M) (Godement.insert X.scalars N) ≫ _ = _
    rw [insert_assoc]
    exact (congrArg (fun t => v ≫ t) (Godement.row X.scalars P).zero).trans (comp_zero))

@[reassoc]
theorem quotient_comm :
    map (𝟙 M) (out N) ≫ quotient v = discontinuous v ≫ out P := by
  let _ := (Godement.row_exact X.scalars N).epi_g
  unfold quotient
  apply factor_eq

@[reassoc]
theorem quotient_natural (a : M ⟶ M') (b : N ⟶ N') (c : P ⟶ L)
    (w : obj M' N' ⟶ L) (e : map a b ≫ w = v ≫ c) :
    map a (Godement.arrow X.scalars b).τ₃ ≫ quotient w =
      quotient v ≫ (Godement.arrow X.scalars c).τ₃ := by
  let _ := (Godement.row_exact X.scalars N).epi_g
  let _ := map_epi (𝟙 M) (out N)
  have eq : map (𝟙 M) (out N) ≫ map a (Godement.arrow X.scalars b).τ₃ =
      map a (Godement.map X.scalars b) ≫ map (𝟙 M') (out N') := by
    rw [map_comp,map_comp,Category.id_comp,Category.comp_id]
    exact congrArg (map a) (Godement.arrow X.scalars b).comm₂₃.symm
  rw [← cancel_epi (map (𝟙 M) (out N)),← Category.assoc,eq,Category.assoc,quotient_comm,
    quotient_comm_assoc,discontinuous_natural_assoc v a b c w e]
  exact congrArg (fun t => discontinuous v ≫ t) (Godement.arrow X.scalars c).comm₂₃
end Tensor
end Oka.Grauert.AnalyticSpace
