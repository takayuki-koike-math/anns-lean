module

public import ANNSUedaBridge.GlobalProjector

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Fiberwise uniqueness makes completion faithful in degree zero -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology

variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

omit [ChartedSpace (ℂ × ℂ) (Total V)] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
theorem term_zero (i : ℕ) (f : Line.Sections P (stageDisc i))
    (hz : ∀ n,sectionTerm P u p h i n f = 0) (y : Total V)
    (hy : y ∈ domain P (stageDisc i)) :
    Scalar.extend P.total (complex P) f y = 0 := by
  obtain ⟨j,hj⟩ := P.cover y.proj
  let t := p.family u h (radial i) f
  have g := t.series (radial i) j y.proj hj (coord P u j y)
    ((p.mem u h (radial i) hj).mp hy)
  have a (k : ℤ) : terms (stageDisc i) (localFamily P u f) k j y.proj = 0 := by
    by_cases l : k < 0
    · exact (radial i).negative ((t.hol j).fiber hj) (zero_mem i) l
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt l)
    rw [← term_apply P u (radial i) p n t hj]
    change value P u p (sectionTerm P u p h i n f) j y.proj = 0
    rw [hz,value_zero P u p n hj]
  have b : localFamily P u f j y.proj (coord P u j y) = 0 := by
    apply g.unique
    simpa only [a,zero_mul] using (hasSum_zero (α:=ℂ) (β:=ℤ))
  unfold localFamily at b
  rwa [insert_coord P u hj] at b

include u p h hd
variable [CompactSpace X] (sp : d.Split)
include sp e in
theorem faithful : Injective (GlobalSections.series (center V)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i,f,rfl⟩ := represent P h e x
  have hz (n : ℕ) : sectionTerm P u p h i n f = 0 := by
    apply include_injective P u h p e n
    rw [map_zero,← extract P u h p e d hd]
    apply (detection sp n _).mp _ n le_rfl
    rw [← level_series,hx,map_zero]
  apply GlobalSections.ext
  intro y
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(domain P (stageDisc i)).isOpen.mem_nhds (center_le P i y.property)] with z hZ
  exact term_zero P u h p i f hz z hZ

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
