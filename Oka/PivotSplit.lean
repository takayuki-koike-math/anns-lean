module

public import Oka.PivotDetect

/-! On a reduced analytic base, a matrix of constant pointwise rank splits on the stalk. -/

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

variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
include hc hD

theorem split_of_rank (v : I → Row S J U) (hp : p ∈ U)
    (h : ∀ᶠ y in 𝓝 p, rowRank D v y ≤ rowRank D v p) :
    let _ := StalkRing.ring D p
    Split (matrix D v hp) := by
  let _ := StalkRing.ring D p
  have r := rowRank_on D v hp
  obtain ⟨e,he⟩ := choose_coordinates (LocalRank.evaluated D v ⟨p,hp⟩) r.le
  let w : I → Row S (Fin (rowRank D v p)) U := fun i k => v i (e k)
  have a : rowRank D v p ≤ rowRank D w p := by
    rw [rowRank_on D w hp]
    exact he
  refine split_project (LinearMap.funLeft (stalk S p) (stalk S p) e) ?_
    (detect_germ D hD v hp e ?_)
  · have z : (StalkRing.eval D p).comp (StalkModule.constants c p) = RingHom.id ℂ :=
      RingHom.ext (LocalRank.evaluate D c p b hc)
    exact ((evaluation D v hp).project e).onto z
      ((StalkRing.jacobson D b p).trans Ideal.jacobson_bot).le (onto_coordinates _ e he)
  · filter_upwards [h,rowRank_lower D w hp] with y hy hw
    exact hy.trans (a.trans hw)

theorem lift_of_rank (v : I → Row S J U) (hp : p ∈ U)
    (h : ∀ᶠ y in 𝓝 p, rowRank D v y = rowRank D v p) : LiftsAt D v p := by
  let _ := StalkRing.ring D p
  exact fun _ => (split_of_rank D c b hc hD v hp (h.mono fun _ e => e.le)).lift _

theorem lift_iff_rank (hr : Coherent S (SheafOfModules.unit S))
    (v : I → Row S J U) (hp : p ∈ U) :
    LiftsAt D v p ↔ ∀ᶠ y in 𝓝 p, rowRank D v y = rowRank D v p :=
  ⟨fun l => (ranks_near D c b hc hr v hp l).mono fun _ h => h.1,lift_of_rank D c b hc hD v hp⟩
end Oka.Grauert.Perfect
