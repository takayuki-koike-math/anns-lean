module

public import Oka.PivotGerms

/-! If the selected rows have full image rank locally, their common kernel is the kernel of the full matrix on germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

theorem detect_germ (hD : ∀ V, Function.Injective (D.map V))
    (v : I → Row S J U) (hp : p ∈ U) (e : K → J)
    (h : ∀ᶠ y in 𝓝 p, rowRank D v y ≤ rowRank D (fun i k => v i (e k)) y) :
    let _ := StalkRing.ring D p
    ∀ x, LinearMap.funLeft (stalk S p) (stalk S p) e (matrix D v hp x) = 0 →
      matrix D v hp x = 0 := by
  let _ := StalkRing.ring D p
  dsimp only
  intro x hx
  obtain ⟨W,j,hw,u,hu⟩ := Locality.represent_family x hp
  have r : row hw u = x := funext hu
  rw [← r,matrix_row D v j] at hx ⊢
  have hz : row hw (fun l => mix v j u (e l)) = 0 := hx
  apply row_zero D hD
  filter_upwards [h,row_zero_near _ hw hz] with y hy he hyw
  let _ := StalkRing.ring D y
  dsimp only
  rw [← matrix_row D v j,← evaluation D v (j hyw)]
  rw [rowRank_on D v (j hyw),rowRank_on D _ (j hyw)] at hy
  apply detect_coordinates (LocalRank.evaluated D v ⟨y,j hyw⟩) e hy
  rw [evaluation D v (j hyw),matrix_row D v j]
  funext k
  have a := congrFun (he hyw) k
  exact (congrArg (StalkRing.eval D y) a).trans (map_zero _)
end Oka.Grauert.Perfect
