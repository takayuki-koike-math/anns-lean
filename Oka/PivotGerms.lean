module

public import Oka.PivotCoordinates
public import Oka.LiftKernelRanks

/-! Coordinate tests for germs of analytic rows on reduced spaces. -/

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

omit [Fintype I] in
theorem row_zero (hD : ∀ V, Function.Injective (D.map V))
    (a : Row S I U) (hp : p ∈ U)
    (h : ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U,
      let _ := StalkRing.ring D y
      sendRow (StalkRing.eval D y) (row hy a) = 0) :
    row hp a = 0 := by
  obtain ⟨W,i,ho,hw⟩ := mem_nhds_iff.mp h
  let V := (⟨W,ho⟩ : Opens Y) ⊓ U
  let j : V ≤ U := inf_le_right
  have hv : p ∈ V := ⟨hw,hp⟩
  have e : cut j a = 0 := by
    funext k
    apply hD V
    apply B.ext
    intro y
    let _ := StalkRing.ring D y.val
    have z := i y.property.1 (j y.property)
    dsimp only at z
    rw [← row_cut j y.property] at z
    rw [Pi.zero_apply,map_zero,map_zero,← StalkRing.eval_germ D y.property]
    exact congrFun z k
  rw [← row_cut j hv,e]
  funext k
  exact map_zero _

theorem row_zero_near (a : Row S I U) (hp : p ∈ U) (h : row hp a = 0) :
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, row hy a = 0 := by
  obtain ⟨V,i,hv,e⟩ := row_vanishes h
  filter_upwards [V.isOpen.mem_nhds hv] with y hy _
  rw [← row_cut i hy,e]
  funext k
  exact map_zero _
end Oka.Grauert.Perfect
