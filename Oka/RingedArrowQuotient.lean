module

public import Oka.RingedArrowGodement

/-! The cokernel arrow for the two Godement short exact sequences over different spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

abbrev cok (M : SheafOfModules.{0} S) := (Godement.row c M).X₃

theorem killed :
    Godement.insert c M ≫ discontinuous σ c d v ≫
      (direct σ).map (cokernel.π (Godement.insert d N)) = 0 := by
  rw [insert_assoc,← Functor.map_comp,cokernel.condition,Functor.map_zero,comp_zero]

def quotient : cok c M ⟶ push σ (cok d N) :=
  cokernel.desc (Godement.insert c M)
    (discontinuous σ c d v ≫ (direct σ).map (cokernel.π (Godement.insert d N))) (killed σ c d v)

@[reassoc]
theorem quotient_comm :
    cokernel.π (Godement.insert c M) ≫ quotient σ c d v =
      discontinuous σ c d v ≫ (direct σ).map (cokernel.π (Godement.insert d N)) :=
  cokernel.π_desc _ _ _

def row : Godement.row c M ⟶ (Godement.row d N).map (direct σ) :=
  ShortComplex.homMk v (discontinuous σ c d v) (quotient σ c d v)
    (insert σ c d v).symm (quotient_comm σ c d v).symm

theorem quotient_natural (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
    (e : a ≫ w = v ≫ (direct σ).map b) :
    (Godement.arrow c a).τ₃ ≫ quotient σ c d w =
      quotient σ c d v ≫ (direct σ).map (Godement.arrow d b).τ₃ := by
  have ha : cokernel.π (Godement.insert c M) ≫ (Godement.arrow c a).τ₃ =
      Godement.map c a ≫ cokernel.π (Godement.insert c M') := (Godement.arrow c a).comm₂₃.symm
  have hb : cokernel.π (Godement.insert d N) ≫ (Godement.arrow d b).τ₃ =
      Godement.map d b ≫ cokernel.π (Godement.insert d N') := (Godement.arrow d b).comm₂₃.symm
  rw [← cancel_epi (cokernel.π (Godement.insert c M)),← Category.assoc,ha,
    Category.assoc,quotient_comm,← Category.assoc,discontinuous_natural σ c d v a b w e,
    quotient_comm_assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,hb]
end Oka.Grauert.Ringed
