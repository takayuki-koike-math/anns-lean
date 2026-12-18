module

public import Oka.LerayNatural

/-! The Leray edge is bijective over a singleton, without any coherence or support assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
open scoped ENat
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [Subsingleton Y] [Nonempty Y]
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

theorem point_bijective (M : SheafOfModules.{0} R) (q : ℕ) :
    Function.Bijective (edge σ M q) := by
  let I := injectiveResolution M
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨y,rfl⟩ := Canonical.compute_onto I q x
    rw [edge_compute] at h
    apply (Canonical.compute_zero I q y).mpr
    rw [← Serre.pointClass_zero σ,← apply_class,h,map_zero]
  · intro x
    let e := Cech.iso σ I q
    obtain ⟨y,hy⟩ := Serre.pointClass_onto σ I q (action e.hom ⊤ x)
    refine ⟨Canonical.compute I q y, ?_⟩
    rw [edge_compute]
    change action e.inv ⊤ (Serre.pointClass σ I q y) = _
    rw [hy,action_comp,e.hom_inv_id]
    rfl
end Oka.Grauert.Leray
