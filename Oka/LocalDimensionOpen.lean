module

public import Oka.AnalyticDimensionOpenGerm
public import Oka.GrauertLocalCoherence
public import Oka.LocalAnalyticSets
public import Oka.AnalyticDimensionBound

/-! Analytic equations on an open subspace descend at each of its points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

theorem equations_up {z : U}
    (h : EquationsAt (onOpen A U) (Subtype.val ⁻¹' E) z) : EquationsAt A E z.val := by
  obtain ⟨P,w,I,i,s,k⟩ := h
  refine ⟨up U P,(up_mem U z).mpr w,I,i,s,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact k ⟨x,hx⟩

theorem analytic_local
    (l : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ AnalyticSubset (onOpen A U) (Subtype.val ⁻¹' E)) :
    AnalyticSubset A E := by
  apply analytic_iff_equations.mpr
  intro x
  obtain ⟨P,i,h⟩ := l x
  exact equations_up (analytic_iff_equations.mp h ⟨x,i⟩)

theorem restrict_bound (U : Opens X) (b : Bounded A E q) :
    Bounded (onOpen A U) (Subtype.val ⁻¹' E) q := by
  intro z hz
  rw [localDim_restrict]
  exact b _ hz
end Oka.Grauert.LocalDimension
