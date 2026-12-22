module

public import ANNS.ChapterIII.MarkedLocalReduction

/-! # ANNS III.2.71–72. Whole components in an analytic high order set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open Components
variable {W K : Set R.space}

theorem open_part (g : IsComplexManifold R) (w : AnalyticSubset R W) :
    IsClopen (interior W) := by
  refine ⟨isOpen_compl_iff.mp ?_,isOpen_interior⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine mem_of_superset ((component_open g x).mem_nhds mem_connectedComponent) ?_
  intro y hy h
  exact hx (Components.propagate (example_2_31_i g)
    (by rw [manifold_regular g]; exact subset_univ _)
    isPreconnected_connectedComponent w hy h mem_connectedComponent)

theorem clopen_germ (v : IsClopen Z) (x : R.space) :
    Z =ᶠ[𝓝 x] univ ∨ Z =ᶠ[𝓝 x] (∅ : Set R.space) := by
  by_cases h : x ∈ Z
  · left
    filter_upwards [v.isOpen.mem_nhds h] with y hy
    exact iff_of_true hy (mem_univ _)
  right
  filter_upwards [v.isClosed.isOpen_compl.mem_nhds h] with y hy
  exact iff_of_false hy (notMem_empty y)

theorem analytic_clopen (v : IsClopen Z) : AnalyticSubset R Z := by
  apply Branches.analytic_all.mpr
  intro x
  rcases clopen_germ v x with a|a
  · rw [setGerm_eq.mpr a]
    exact Branches.analytic_germ (all_analytic R) x
  rw [setGerm_eq.mpr a]
  exact Branches.analytic_germ (empty_analytic R) x

theorem smooth_clopen (g : IsComplexManifold R) (v : IsClopen Z) : Smooth R Z := by
  refine ⟨analytic_clopen v,?_⟩
  intro x hx
  have e : Z =ᶠ[𝓝 x] univ := by
    filter_upwards [v.isOpen.mem_nhds hx] with y hy
    exact iff_of_true hy (mem_univ _)
  obtain ⟨d,t⟩ := (Components.regular_iff (p := x) (example_2_31_i g)).mp
    (by rw [manifold_regular g]; exact mem_univ _)
  exact ⟨d,(SmoothLocus.congr e).mpr t⟩

theorem boundary_analytic (g : IsComplexManifold R) (w : AnalyticSubset R W) :
    AnalyticSubset R (W \ interior W) := by
  apply Branches.analytic_all.mpr
  intro x
  rcases clopen_germ (open_part g w) x with a|a
  · have e : W \ interior W =ᶠ[𝓝 x] (∅ : Set R.space) := by
      filter_upwards [a] with y hy
      exact iff_of_false (fun h => h.2 (hy.mpr (mem_univ _))) (notMem_empty y)
    rw [setGerm_eq.mpr e]
    exact Branches.analytic_germ (empty_analytic R) x
  have e : W \ interior W =ᶠ[𝓝 x] W := by
    filter_upwards [a] with y hy
    exact ⟨fun h => h.1,fun h => ⟨h,fun u => notMem_empty y (hy.mp u)⟩⟩
  rw [setGerm_eq.mpr e]
  exact Branches.analytic_germ w x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
