module

public import Oka.SphereFunctions
public import Oka.LinearBoundary
public import Oka.GlobalConstants

/-! Degree zero on the sphere with the natural complex structure on Ext cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre


def constants :
    let _ := sectionsModule sphere_atlas.scalars O.unit
    ℂ ≃ₗ[ℂ] Sec O.unit ⊤ :=
  let _ := sectionsModule sphere_atlas.scalars O.unit
  { toFun := sphere_atlas.scalars
    invFun := fun s => O.val s (phi false 0)
    map_add' := fun x y => map_add _ x y
    map_smul' := fun x y => map_mul sphere_atlas.scalars x y
    left_inv := fun z => sphere_atlas.ev_scalars z ⟨phi false 0,trivial⟩
    right_inv := fun s => O.ext fun x =>
      (sphere_atlas.ev_scalars _ x).trans (value_constant s x).symm }

def hzeroEquiv :
    let _ := complexModule sphere_atlas.scalars O.unit 0
    ℂ ≃ₗ[ℂ] (under O.unit).H 0 :=
  let _ := complexModule sphere_atlas.scalars O.unit 0
  let _ := sectionsModule sphere_atlas.scalars O.unit
  constants.trans (zeroEquiv sphere_atlas.scalars O.unit)

theorem hzero_dimension :
    let _ := complexModule sphere_atlas.scalars O.unit 0
    Module.finrank ℂ ((under O.unit).H 0) = 1 := by
  let _ := complexModule sphere_atlas.scalars O.unit 0
  exact hzeroEquiv.finrank_eq.symm.trans (Module.finrank_self ℂ)

theorem hzero_ideal {D : Set Sphere} (h : D.Nonempty) :
    Subsingleton ((under (O.vanishingIdeal D)).H 0) := by
  obtain ⟨p,hp⟩ := h
  have he (x : (under (O.vanishingIdeal D)).H 0) : x = 0 := by
    obtain ⟨s,rfl⟩ := (hzero _).surjective x
    apply (hzero _).map_eq_zero_iff.mpr
    apply Subtype.ext
    change s.val = (0 : Coeff O.R ⊤)
    apply O.ext
    intro y
    rw [map_zero]
    exact (global_constant s.val y p).trans (s.property ⟨p,trivial⟩ hp)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end Oka.Grauert.ProjectiveLine
