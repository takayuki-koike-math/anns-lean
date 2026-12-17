module

public import ANNS.ChapterIII.HolomorphicBundle
public import Mathlib.Topology.VectorBundle.Basic

/-! # ANNS III.2.11. Actual vector bundles with a holomorphic trivializing family -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

/-- A rank-r presentation. The fiberwise linearity is the one in mathlib.
It suffices to specify the holomorphic trivializations that cover the base. -/
structure Presentation (A : Atlas X) (V : X → Type)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (r : ℕ) [TopologicalSpace (TotalSpace (H r) V)] where
  total : Atlas (TotalSpace (H r) V)
  I : Type
  e : I → Trivialization (H r) (π (H r) V)
  cover : ∀ x, ∃ i, x ∈ (e i).baseSet
  linear : ∀ i, (e i).IsLinear ℂ
  hol : ∀ i, ChartPair A total (e i)

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

attribute [local instance] linear

def ofTransitions {κ : Type} {D : CousinData.Atlas κ X (TotalSpace (H r) V)
    (ComplexGL r) (H r) (π (H r) V)} (h : Transitions A D)
    (hl : ∀ i, (D.trivialization i).IsLinear ℂ) : Presentation A V r where
  total := h.total
  I := κ
  e := D.trivialization
  cover := D.cover
  linear := hl
  hol := h.charts

theorem projection : P.total.Regular A (π (H r) V) := by
  intro z
  obtain ⟨i,hi⟩ := P.cover z.proj
  have hz : z ∈ (P.e i).source := (P.e i).mem_source.mpr hi
  apply ((Atlas.fst A (plain r) _).comp ((P.hol i).forward z hz)).congr
  exact ((P.e i).open_source.eventually_mem hz).mono fun y hy ↦ (P.e i).proj_toFun y hy

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold P.total.object := by
  let := BundleAtlas.countable_total P.e P.cover
  let := BundleAtlas.separated_total P.e P.cover P.projection.continuous
  exact P.total.manifold

def U (i : P.I) : Opens X := ⟨(P.e i).baseSet,(P.e i).open_baseSet⟩

def read (i : P.I) (x : X) : V x →ₗ[ℂ] H r := (P.e i).linearMapAt ℂ x

def write (i : P.I) (x : X) : H r →ₗ[ℂ] V x := (P.e i).symmₗ ℂ x

theorem read_apply {i : P.I} (hx : x ∈ P.U i) (v : V x) :
    P.read i x v = (P.e i ⟨x,v⟩).2 := by
  rw [read,Trivialization.coe_linearMapAt_of_mem _ hx]

theorem write_read {i : P.I} (hx : x ∈ P.U i) (v : V x) :
    P.write i x (P.read i x v) = v :=
  (P.e i).symmₗ_linearMapAt hx v

theorem read_write {i : P.I} (hx : x ∈ P.U i) (v : H r) :
    P.read i x (P.write i x v) = v := by
  rw [write,Trivialization.symmₗ_apply _ hx,read,Trivialization.linearMapAt_symm _ hx]

def frameEquiv (i : P.I) (x : X) (hx : x ∈ P.U i) : V x ≃ₗ[ℂ] H r :=
  LinearEquiv.ofLinearMap (P.read i x) (P.write i x)
    (LinearMap.ext (P.read_write hx)) (LinearMap.ext (P.write_read hx))

include P in
theorem rank (x : X) : Module.finrank ℂ (V x) = r := by
  obtain ⟨i,hx⟩ := P.cover x
  rw [(P.frameEquiv i x hx).finrank_eq]
  simp [H]

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
