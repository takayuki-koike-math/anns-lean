module

public import ANNS.ChapterIII.NemirovskiRegular
public import ANNS.ChapterIII.NemirovskiSurface
public import ANNS.ChapterIII.LeviLeaves

/-! # ANNS III.2.191. The boundary and interior tests on a neighborhood of a regular Levi-flat zero set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

open Defining Hypersurface

theorem smooth_real (h : A.RealCOn ∞ ψ univ) : SmoothReal A ψ := by
  intro n c hc z hz
  have v : ContDiffAt ℝ ∞ (ψ ∘ c.symm) (c (c.symm z)) :=
    (Atlas.realC_iff hc (c.map_target hz)).mp (h _ trivial)
  rwa [c.right_inv hz] at v

theorem test (b : A.Pure 2) (h : A.RealCOn ∞ ψ univ)
    (p : A.PshOn (Plane.ofReal ψ) univ) (r : RegularPoint A ψ x)
    (d : A.RealCAt ∞ f x) (q : A.StrictPshAt (Plane.ofReal f) x) : InteriorTest A ψ f x := by
  have j := b.admitted x
  have v := b.mem x
  refine ⟨b.coord x,j,v,r.chart (h x trivial) j v,?_,?_,(Atlas.strict_chart_iff j v).mp q⟩
  · have s := Atlas.open_coords (⟨2,b.coord x⟩ : Chart X) (isOpen_univ (X:=X))
    exact (proposition_2_81 s ((h.chart j).of_le (by simp))).mp
      (Atlas.psh_coords j p) _ (Atlas.mem_coords v (mem_univ x))
  have g : ContDiffAt ℝ ∞ (f ∘ (b.coord x).symm) (b.coord x x) :=
    (Atlas.realC_iff j v).mp d
  exact g.of_le (by simp)

theorem flat_boundary (b : A.Pure 2) (h : A.RealCOn ∞ ψ W) (l : LeviLeaf.Flat A M)
    (z : ∀ x ∈ W, x ∈ M ↔ ψ x = 0) (r : ∀ x ∈ W, RegularPoint A ψ x) :
    FlatZero (A.openAtlas W) ((W : Set X).domRestrict ψ) := by
  let c := Atlas.open_pure b W
  intro x hx
  have p := (z _ x.property).mpr hx
  have d : (A.openAtlas W).RealCOn ∞ ((W : Set X).domRestrict ψ) univ :=
    fun y _ => (real_open b y).mpr (h _ y.property)
  let e := b.coord x.val
  have u := b.mem x.val
  refine ⟨c.coord x,c.admitted x,c.mem x,LeviLeaf.hypersurface e M,?_,
    l _ (b.admitted x.val)⟩
  refine ⟨?_,?_,?_,(regular_open b x (h _ x.property) (r _ x.property)).chart
    (d x trivial) (c.admitted x) (c.mem x)⟩
  · rw [Serre.OnOpen.value b W]
    exact ⟨e.map_source u,show e.symm (e x.val) ∈ M by rwa [e.left_inv u]⟩
  · filter_upwards [(c.coord x).open_target.eventually_mem ((c.coord x).map_source
      (c.mem x))] with y hy
    exact smooth_real d (c.admitted x) y hy
  rw [Serre.OnOpen.value b W]
  filter_upwards [e.open_target.eventually_mem (e.map_source u),
    Serre.OnOpen.near b W (c.mem x)] with y hy ht
  change (y ∈ e.target ∧ e.symm y ∈ M) ↔ ψ ((c.coord x).symm y).val = 0
  change ((c.coord x).symm y).val = e.symm y at ht
  rw [and_iff_right hy,← ht]
  exact z _ ((c.coord x).symm y).property

end ANNS.ChapterIII.Nemirovski
