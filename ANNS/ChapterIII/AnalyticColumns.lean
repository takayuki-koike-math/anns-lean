module

public import ANNS.ChapterIII.LocalFormSmooth
public import ANNS.ChapterIII.ZeroDbarForms
public import ANNS.ChapterIII.FormTransition

/-! # ANNS III.2.17. Realize a column of holomorphic exterior tensors by analytic coefficients. -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

namespace Display

variable {P} (a b c : P.Display)

theorem realize_good (f : X → Fin r → Bidegree.Alg a.dim)
    (ht : ∀ x ∈ a.base, ∀ i, ofType p 0 (f x i))
    (hg : ∀ x ∈ a.base, ∀ i, ∀ d : Bidegree.Alg a.dim →ₗ[ℂ] ℂ,
      A.Good (fun y ↦ d (f y i)) x) :
    ∃ v : Column a.domain r, WithFrame.component a.domain r .anti v = 0 ∧
      ∀ x ∈ a.base, ∀ i, a.atPoint x v i = f x i := by
  have ha (i : Fin r) (d : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
      AnalyticOnNhd ℂ (fun z ↦ d (f (a.e.symm z) i)) a.domain :=
    fun _ hz ↦ a.analytic (f := fun y ↦ d (f y i)) hz (hg _ (a.from_domain hz) i d)
  have hs (i : Fin r) (d : Bidegree.Alg a.dim →ₗ[ℂ] ℂ) :
      ContDiffOn ℝ ∞ (fun z ↦ d (f (a.e.symm z) i)) a.domain :=
    fun _ hz ↦ (((ha i d _ hz).contDiffAt).restrict_scalars ℝ).contDiffWithinAt
  have hv (i : Fin r) : ∃ v : WithFrame.Local a.domain, ∀ z ∈ a.domain,
      Bidegree.evaluate a.domain z v = f (a.e.symm z) i := by
    obtain ⟨v,hv⟩ := (scalarTable a.domain).vector (fun z ↦ f (a.e.symm z.val) i) (fun d ↦
      ⟨ofSmooth _ (hs i d),fun z ↦ (ofSmooth_eq _ (hs i d) z.property).eq_of_nhds⟩)
    exact ⟨v,fun z hz ↦ hv ⟨z,hz⟩⟩
  choose v he using hv
  refine ⟨v,?_,fun x hx i ↦ ?_⟩
  · funext i
    have htype : v i ∈ Bidegree.forms (Scalar a.domain) a.dim p 0 := by
      apply type_of_evaluate
      intro y hy
      rw [he i y hy]
      exact ht _ (a.from_domain hy) _
    apply (zero_iff_analytic htype).mpr
    intro d y hy
    exact (ha i d y hy).congr ((a.domain.isOpen.eventually_mem hy).mono
      fun _ hz ↦ congrArg d (he i _ hz).symm)
  · rw [atPoint,he i _ (a.to_domain hx),a.e.left_inv (a.source hx)]

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
