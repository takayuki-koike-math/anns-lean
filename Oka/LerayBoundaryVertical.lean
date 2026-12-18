module

public import Oka.LerayBoundaryCycles

/-! Actions of the horseshoe maps on the vertical Ext connecting homomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)

open CategoryTheory.Abelian

theorem negative {M N : SheafOfModules.{0} R} (a : M ⟶ N) (q : ℕ) (x : (under M).H q) :
    Sheaf.H.map (mapAb (-a)) q x = -Sheaf.H.map (mapAb a) q x := by
  change x.comp (Ext.mk₀ ((SheafOfModules.toSheaf R).map (-a))) (add_zero q) = _
  rw [Functor.map_neg,Ext.mk₀_neg,Ext.comp_neg]
  rfl

abbrev vert (q : ℕ) :
    (under C.X₃).H q →+ (under C.X₁).H (q+1) :=
  Sheaf.H.δ (under_exact e) q (q+1) rfl

theorem initial (n : ℕ) (x : (under C.X₃).H n) :
    Serre.δ I 0 n (Sheaf.H.map (mapAb (lift T 0)) n x) = -vert e n x := by
  have r : Serre.δ I 0 n (Sheaf.H.map (mapAb (-lift T 0)) n x) =
      Sheaf.H.map (mapAb (𝟙 C.X₁)) (n+1) (vert e n x) :=
    Sheaf.H.δ_naturality n (n+1) rfl (under_exact e) (under_exact (row_exact I 0))
      ((SheafOfModules.toSheaf R).mapShortComplex.map (start T)) x
  rw [negative,map_neg,show mapAb (𝟙 C.X₁) = 𝟙 (under C.X₁) from (SheafOfModules.toSheaf R).map_id C.X₁,Sheaf.H.map_id_apply] at r
  exact neg_eq_iff_eq_neg.mp r

theorem cross (j n : ℕ) (x : (under (syz J (j+1))).H n) :
    Serre.δ I (j+1) n (Sheaf.H.map (mapAb (lift T (j+1))) n x) =
      -Sheaf.H.map (mapAb (lift T j)) (n+1) (Serre.δ J j n x) := by
  have r : Serre.δ I (j+1) n (Sheaf.H.map (mapAb (-lift T (j+1))) n x) =
      Sheaf.H.map (mapAb (lift T j)) (n+1) (Serre.δ J j n x) :=
    Sheaf.H.δ_naturality n (n+1) rfl (under_exact (row_exact J j))
      (under_exact (row_exact I (j+1))) ((SheafOfModules.toSheaf R).mapShortComplex.map (chain T j)) x
  rw [negative,map_neg] at r
  exact neg_eq_iff_eq_neg.mp r
end Oka.Grauert.LerayBoundary
