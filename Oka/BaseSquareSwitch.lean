module

public import Oka.BaseSquareDefinition

/-! Canonical exchange isomorphism for the two composite underived direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)

variable (N)

def forward : push σ (push η N) ⟶ push κ (push τ N) where
  val := {
    app U := ModuleCat.ofHom (X := (push σ (push η N)).val.obj U)
      (Y := (push κ (push τ N)).val.obj U)
      { toFun := rst N (inc sq U.unop)
        map_add' s t := map_add (N.val.map (homOfLE (inc sq U.unop)).op).hom s t
        map_smul' := by
          intro a s
          change rst N _ (pull η _ (pull σ _ a) • (show Sec N (pre h (pre f U.unop)) from s)) =
            pull τ _ (pull κ _ a) • rst N (inc sq U.unop) s
          rw [rst_smul,sq.scalars] }
    naturality := by
      intro U V i
      ext s
      exact (rst_rst N (inc sq V.unop) (pre_le h (pre_le f i.unop.le)) s).trans
        (rst_rst N (pre_le g (pre_le k i.unop.le)) (inc sq U.unop) s).symm }

def reverse : push κ (push τ N) ⟶ push σ (push η N) where
  val := {
    app U := ModuleCat.ofHom (X := (push κ (push τ N)).val.obj U)
      (Y := (push σ (push η N)).val.obj U)
      { toFun := rst N (back sq U.unop)
        map_add' s t := map_add (N.val.map (homOfLE (back sq U.unop)).op).hom s t
        map_smul' := by
          intro a s
          change rst N _ (pull τ _ (pull κ _ a) • (show Sec N (pre g (pre k U.unop)) from s)) =
            pull η _ (pull σ _ a) • rst N (back sq U.unop) s
          rw [rst_smul,ring_back sq] }
    naturality := by
      intro U V i
      ext s
      exact (rst_rst N (back sq V.unop) (pre_le g (pre_le k i.unop.le)) s).trans
        (rst_rst N (pre_le h (pre_le f i.unop.le)) (back sq U.unop) s).symm }

def exchange : push σ (push η N) ≅ push κ (push τ N) where
  hom := forward sq N
  inv := reverse sq N
  hom_inv_id := by
    ext U s
    exact (rst_rst N (back sq U.unop) (inc sq U.unop) s).trans (rst_id _ _)
  inv_hom_id := by
    ext U s
    exact (rst_rst N (inc sq U.unop) (back sq U.unop) s).trans (rst_id _ _)
end Oka.Grauert.BaseSquare
