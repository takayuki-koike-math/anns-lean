module

public import ANNS.ChapterIII.SurfaceJacobianStep

/-! # ANNS III.2.71–72. Differentiation of holomorphic germs in a fixed direction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
open Oka (HolGerm)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace GermDer

def scalar (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : ℂ →+* HolGerm V where
  toFun c := Oka.HolGerm.ofFun (fun _ => c) analyticAt_const
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem analytic (v : V) {f : V → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun z => fderiv ℂ f z v) 0 := by
  let ev : (V →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
  exact (ev.analyticAt _).comp hf.fderiv

def dir (v : V) (a : HolGerm V) : HolGerm V :=
  Oka.HolGerm.ofFun _ (analytic v a.representative_analytic)

theorem read (v : V) {a : HolGerm V} {f : V → ℂ}
    (he : a.val = (f : Germ (𝓝 (0 : V)) ℂ)) :
    (dir v a).val = (↑(fun z => fderiv ℂ f z v) : Germ (𝓝 (0 : V)) ℂ) := by
  have hr := Germ.coe_eq.mp (a.representative_germ.trans he)
  apply Germ.coe_eq.mpr
  filter_upwards [hr.fderiv (𝕜 := ℂ)] with z hz
  exact DFunLike.congr_fun hz v

theorem rep (v : V) (a : HolGerm V) :
    (dir v a).val = (↑(fun z => fderiv ℂ a.representative z v) : Germ (𝓝 (0 : V)) ℂ) :=
  rfl

theorem constant (v : V) (c : ℂ) : dir v (scalar V c) = 0 := by
  apply Subtype.ext
  rw [read v (f := Function.const V c) rfl,fderiv_const]
  rfl

end GermDer

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
