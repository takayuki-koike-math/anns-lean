module

public import ANNS.ChapterIII.DolbeaultChartRestriction

/-! # ANNS III.2.114. A smooth local primitive on a general holomorphic bundle -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace Display

open Bidegree.WithFrame.Connection

variable (a : P.Display)

theorem smaller_smooth (hx : x ∈ a.base) :
    ∃ T : Opens X,x ∈ (a.cut T).base ∧
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (Scalar a.domain) a.dim p (q+1),onForms a.domain .anti u = 0 →
        ∃ v ∈ forms (Scalar (a.cut T).domain) a.dim p q,
          onForms (a.cut T).domain .anti v = restrictSmooth (a.cut_domain_le T) u := by
  obtain ⟨D,hd,h,he⟩ := smooth_local_exact (a.to_domain hx)
  obtain ⟨T,hT,rfl⟩ := a.cut_domain_exists h hx hd
  exact ⟨T,hT,he⟩

theorem smooth_primitive (ha : a.base ≤ U) (hx : x ∈ a.base) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∀ ⦃p q : ℕ⦄,∀ u : P.Form U p (q+1),
      P.dbar U p (q+1) u = 0 →
      ∃ v : P.Form W p q,P.dbar W p q v = P.restrictForm p (q+1) h u := by
  obtain ⟨T,hT,hl⟩ := a.smaller_smooth hx
  refine ⟨(a.cut T).base,hT,(a.cut_le T).trans ha,?_⟩
  intro p q u hu
  have hz (i : Fin r) : onForms a.domain .anti (u.val ⟨a,ha⟩ i) = 0 := by
    rw [← P.formula_145 u a ha i,hu]
    rfl
  choose v hv he using fun i ↦ hl _ (u.degree a ha i) (hz i)
  refine ⟨(a.cut T).assemble v (p := p) (q := q) hv,(a.cut T).form_ext ?_⟩
  funext i
  rw [P.formula_145,(a.cut T).assemble_column]
  change onForms (a.cut T).domain .anti (v i) = u.val ⟨a.cut T,(a.cut_le T).trans ha⟩ i
  rw [u.change (a.cut T) a _ ha (a.cut_le T),a.transform_cut]
  exact he i

end Display

/-- III.2.114, smooth version; the common smaller neighborhood does not depend
on the bidegree or the particular section. -/
theorem lemma_2_114_smooth (P : Presentation A V r) (hx : x ∈ U) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∀ ⦃p q : ℕ⦄,∀ u : P.Form U p (q+1),
      P.dbar U p (q+1) u = 0 →
      ∃ v : P.Form W p q,P.dbar W p q v = P.restrictForm p (q+1) h u := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  exact (a.cut U).smooth_primitive (a.cut_in U) ⟨ha,hx⟩

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
