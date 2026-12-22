module

public import ANNS.ChapterIII.ToroidalCommonCover

/-! # ANNS III.2.202. An explicit open cover on which the factors give local frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}

variable {C D : Cycle (structureAtlas R θ) U} {F G : Factor (periods a θ)}
variable {S : Frames C} {T : Frames D}


structure Window (R : Windows a) (θ : ℝ) where
  source : Opens E
  inj : InjOn (proj R θ) source

namespace Window

variable (i : Window R θ)

def image : Opens (Space R θ) :=
  ⟨proj R θ '' i.source,(proj_quotient R θ).isOpenMap _ i.source.isOpen⟩

theorem cover (R : Windows a) (θ : ℝ) : iSup (image (R:=R) (θ:=θ)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := proj_surj R θ z
  obtain ⟨D,hD,hx,hi⟩ := proj_inj R θ x
  exact Opens.mem_iSup.mpr ⟨⟨⟨D,hD⟩,hi⟩,x,hx,rfl⟩

theorem above (hx : proj R θ x ∈ i.image) :
    ∃ k : Lattice,x - periods a θ k ∈ i.source := by
  obtain ⟨y,hy,e⟩ := hx
  obtain ⟨k,rfl⟩ := (proj_eq R θ).mp e
  exact ⟨k,by rwa [add_sub_cancel_right]⟩

def key (x : E) := if hx : proj R θ x ∈ i.image then (i.above hx).choose else (0 : Lattice)

theorem key_in (hx : proj R θ x ∈ i.image) : x - periods a θ (i.key x) ∈ i.source := by
  rw [key,dite_eq_left hx]
  exact (i.above hx).choose_spec

theorem key_eq (k : Lattice) (h : x - periods a θ k ∈ i.source) : i.key x = k := by
  have e (j : Lattice) : proj R θ (x - periods a θ j) = proj R θ x := by
    rw [sub_eq_add_neg,← map_neg,proj_period]
  have t := i.inj (i.key_in ⟨_,h,e k⟩) h ((e _).trans (e _).symm)
  exact periods_injective R θ (sub_right_injective t)

def multiplier (F : Factor (periods a θ)) (x : E) :=
  F.value (i.key x) (x - periods a θ (i.key x))

theorem mult_hol (F : Factor (periods a θ)) (hx : proj R θ x ∈ i.image) :
    AnalyticAt ℂ (i.multiplier F) x := by
  let k := i.key x
  have h : AnalyticAt ℂ (fun z => z - periods a θ k) x := analyticAt_id.sub analyticAt_const
  apply ((F.hol k).1.translated (-(periods a θ k)) x).congr
  filter_upwards [h.continuousAt.eventually (i.source.isOpen.eventually_mem (i.key_in hx))]
    with z hz
  rw [multiplier,i.key_eq k hz,sub_eq_add_neg]

theorem mult_shift (F : Factor (periods a θ)) (hx : proj R θ x ∈ i.image) (k : Lattice) :
    i.multiplier F (x + periods a θ k) = F.value k x * i.multiplier F x := by
  let l := i.key x
  have e : x + periods a θ k - periods a θ (k+l) = x - periods a θ l := by
    rw [map_add]; abel
  have j := i.key_eq (x:=x+periods a θ k) (k+l) (by rw [e]; exact i.key_in hx)
  rw [multiplier,j,e,F.add,sub_add_cancel]
  rfl
end Window

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
