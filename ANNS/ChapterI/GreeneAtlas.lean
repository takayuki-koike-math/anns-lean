module

public import ANNS.ChapterI.GreeneApproximation
public import ANNS.ChapterI.GreeneEmbedding

/-! # ANNS I.8.66 — a scalar elliptic solution sheaf in charts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

variable [ChartedSpace (Chart n) M]

/-- A real solution space described by its local scalar differential expressions. -/
structure EllipticKernel (H : Submodule ℝ C(M,ℝ)) (n m : ℕ)
    [ChartedSpace (Chart n) M] where
  op : M → Coefficients n 1 m
  smooth (a : M) : SmoothCoefficients (chartAt (Chart n) a).target (op a)
  elliptic (a : M) : ∀ x ∈ (chartAt (Chart n) a).target,EllipticAt (op a) x
  criterion (f : C(M,ℝ)) : f ∈ H ↔ ∀ a,Solves (op a) (chartAt (Chart n) a).target
    (chartAt (Chart n) a).symm f

namespace EllipticKernel

variable (P : EllipticKernel H n m)
include P

theorem closed [LocallyCompactSpace M] [SecondCountableTopology M] :
    IsClosed (H : Set C(M,ℝ)) := by
  rw [show (H : Set C(M,ℝ)) = ⋂ a : M,{f | Solves (P.op a) (chartAt (Chart n) a).target
      (chartAt (Chart n) a).symm f} by
    ext f
    rw [mem_iInter]
    exact P.criterion f]
  exact isClosed_iInter fun a ↦ closed_solutions (chartAt (Chart n) a).open_target
    (P.smooth a) (P.elliptic a) (chartAt (Chart n) a).continuousOn_symm

theorem regular [IsManifold 𝓘(ℝ,Chart n) ∞ M] (f : H) :
    ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℝ) ∞ f.val := by
  intro x
  let c := chartAt (Chart n) x
  have hs := ((P.criterion f.val).mp f.property x).1
  have h₁ := (contMDiffOn_iff_contDiffOn.mpr hs).comp
    (contMDiffOn_chart (I := 𝓘(ℝ,Chart n)) (x := x)) c.mapsTo
  apply (h₁.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with y hy
  exact (congrArg f.val (c.left_inv hy)).symm

theorem separates [IsManifold 𝓘(ℝ,Chart n) ∞ M]
    (h₀ : ∀ x y : M,x ≠ y → ∃ f : H,f.val x ≠ f.val y)
    (h₁ : ∀ a : M,∀ x ∈ (chartAt (Chart n) a).target,∀ v : Chart n,v ≠ 0 →
      LocalApprox H (chartAt (Chart n) a).symm (chartAt (Chart n) a).target x v) :
    Separates (Chart n) H where
  smooth := P.regular
  point := h₀
  tangent a x hx v hv := (h₁ a x hx v hv).separate (P.smooth a) (P.elliptic a)
    (chartAt (Chart n) a).continuousOn_symm (fun f ↦ (P.criterion f.val).mp f.property a)

end EllipticKernel

end ANNS.GreeneWu
