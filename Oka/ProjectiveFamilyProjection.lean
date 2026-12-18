module

public import Oka.ProjectiveFamilyRegular
public import Oka.SphereFunctions
public import Oka.ChartTests

/-! The projection of the relative projective line has the base as its direct image ringed space over every open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


def horizontalMap (x : Sphere) : Map B A (horizontal x) := by
  apply Map.ofPull
  intro D s
  let u : ℂ → P × ℂ := fun z => (x.val,z)
  let w := functionOfSection totalOpen D (E := ℂ × ℂ) s
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ u := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have e (y : Base) (hy : y ∈ pre (horizontal x) D) : AnalyticAt ℂ (w ∘ u) y.val := by
    apply SiteSections.holNear_analytic.mp
    have k : HolNear (ℂ × ℂ) w (u y.val) :=
      holNear_section totalOpen D s _ ⟨horizontal x y,hy,rfl⟩
    exact ((h.continuous.tendsto y.val).eventually k).mono fun z hz => hz.comp z (h z)
  obtain ⟨t,ht⟩ := plane.model.pull _ (w ∘ u) e
  exact ⟨t,fun y => (ht y).trans (functionOfSection_value totalOpen D (E := ℂ × ℂ)
    s ⟨horizontal x y.val,y.property⟩)⟩

variable {D : Opens Base}

theorem constant_slice (s : Coeff A.R (pre π D)) (p : Base) (hp : p ∈ D)
    (x y : Sphere) :
    A.ev ⟨pair x p,hp⟩ s = A.ev ⟨pair y p,hp⟩ s := by
  have i : ⊤ ≤ pre (slice p) (pre π D) := fun _ _ => hp
  let t := ρ O.R i (pull (sliceMap p).ringMap (pre π D) s)
  have l (z : Sphere) : O.val t z = A.ev ⟨pair z p,hp⟩ s :=
    (O.res i ⟨z,trivial⟩ _).trans ((sliceMap p).ev s ⟨z,hp⟩)
  exact (l x).symm.trans ((global_constant t x y).trans (l y))

theorem direct_sections (D : Opens Base) : Function.Bijective (pull family.σ D) := by
  let u := phi false 0
  constructor
  · intro a b h
    apply B.ext
    rintro ⟨p,hp⟩
    let x : pre π D := ⟨pair u p,hp⟩
    exact (projection.ev a x).symm.trans ((congrArg (A.ev x) h).trans (projection.ev b x))
  intro s
  let l := horizontalMap u
  let c : D ≤ pre (horizontal u) (pre π D) := fun _ h => h
  let t := ρ B.R c (pull l.ringMap (pre π D) s)
  refine ⟨t,A.ext ?_⟩
  rintro ⟨x,hx⟩
  refine (projection.ev t ⟨x,hx⟩).trans ?_
  refine (B.res c ⟨π x,hx⟩ _).trans ?_
  refine (l.ev s ⟨π x,hx⟩).trans ?_
  exact constant_slice s (π x) hx u (fst x)
end Oka.Grauert.ProjectiveFamily
