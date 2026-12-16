module

public import Oka.CohomologyCompute
public import Oka.DerivedNaturality

/-! The comparison of injective resolutions induces a map of every syzygy row. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)


open InjectiveResolution

def syzMap : ∀ j : ℕ, syz I j ⟶ syz J j
  | 0 => a
  | n+1 => kernel.lift _ (inc I (n+1) ≫ (desc a J I).f (n+1)) (by
      rw [Category.assoc,(desc a J I).comm,← Category.assoc,inc_d,zero_comp])

theorem syzMap_inc (j : ℕ) :
    syzMap a I J j ≫ inc J j = inc I j ≫ (desc a J I).f j := by
  cases j with
  | zero => exact (desc_commutes_zero a J I).symm
  | succ n => exact kernel.lift_ι _ _ _

theorem proj_syzMap (j : ℕ) :
    proj I j ≫ syzMap a I J (j+1) = (desc a J I).f j ≫ proj J j := by
  rw [← cancel_mono (inc J (j+1)),Category.assoc,Category.assoc,syzMap_inc,
    ← Category.assoc,proj_inc,proj_inc]
  exact ((desc a J I).comm j (j+1)).symm

def rowMap (j : ℕ) : row I j ⟶ row J j :=
  ShortComplex.homMk (syzMap a I J j) ((desc a J I).f j) (syzMap a I J (j+1))
    (syzMap_inc a I J j) (proj_syzMap a I J j).symm

abbrev mapAb (e : M ⟶ N) := (SheafOfModules.toSheaf R).map e

theorem delta_natural (j n : ℕ) (x : (under (syz I (j+1))).H n) :
    Serre.δ J j n (Sheaf.H.map (mapAb (syzMap a I J (j+1))) n x) =
      Sheaf.H.map (mapAb (syzMap a I J j)) (n+1) (Serre.δ I j n x) :=
  Sheaf.H.δ_naturality n (n+1) rfl (under_exact (row_exact I j)) (under_exact (row_exact J j))
    ((SheafOfModules.toSheaf R).mapShortComplex.map (rowMap a I J j)) x

end Oka.Grauert.Canonical
