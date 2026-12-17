module

public import ANNS.ChapterIII.ComplexCharts

/-! # ANNS III.2.3(iv). Charts on a finite indexed product, including the empty product -/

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

namespace Chart

variable {a : Chart X} {b : Chart Y} {c : Chart Z} {x : X} {y : Y} {z : Z}

variable {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, TopologicalSpace (T i)]

def flat (d : ι → ℕ) : (∀ i, H (d i)) ≃L[ℂ] H (∑ i, d i) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi_fintype]
    simp [H])

def family (a : ∀ i, Chart (T i)) : Chart (∀ i, T i) :=
  ⟨∑ i, (a i).dim,(OpenPartialHomeomorph.pi fun i ↦ (a i).e).transHomeomorph
    (flat fun i ↦ (a i).dim).toHomeomorph⟩

variable {u : ∀ i, Chart (T i)} {p : ∀ i, T i}

theorem mem_family : p ∈ (family u).e.source ↔ ∀ i, p i ∈ (u i).e.source :=
  ⟨fun h i ↦ h i trivial,fun h i _ ↦ h i⟩

theorem family_intro {f : X → ∀ i, T i} (h : ∀ i, RegularAt a (u i) (fun t ↦ f t i) x) :
    RegularAt a (family u) f x := by
  refine ⟨continuousAt_pi.mpr (fun i ↦ (h i).1),?_⟩
  have ht := (analyticAt_pi_iff (f := fun i ↦ coord a (u i) (fun t ↦ f t i))).mpr
    (fun i ↦ (h i).2)
  exact ((flat fun i ↦ (u i).dim).analyticAt _).comp ht

theorem eval (i : ι) (hp : p ∈ (family u).e.source) :
    RegularAt (family u) (u i) (fun f ↦ f i) p := by
  let g := flat fun j ↦ (u j).dim
  let v := (ContinuousLinearMap.proj (R := ℂ) (φ := fun j ↦ H (u j).dim) i).comp
    g.symm.toContinuousLinearMap
  have h : AnalyticAt ℂ (coord (u i) (u i) id) (v ((family u).e p)) := by
    change AnalyticAt ℂ _ (g.symm (g fun j ↦ (u j).e (p j)) i)
    rw [g.symm_apply_apply]
    exact (identity (mem_family.mp hp i)).2
  exact ⟨(continuous_apply i).continuousAt,h.comp (v.analyticAt _)⟩

theorem family_change {v : ∀ i, Chart (T i)} (h : ∀ i, RegularAt (u i) (v i) id (p i))
    (hp : p ∈ (family u).e.source) : RegularAt (family u) (family v) id p :=
  family_intro fun i ↦ (h i).comp (eval i hp) hp (mem_family.mp hp i)

end Chart

end ANNS.ChapterIII.ComplexGeometry
