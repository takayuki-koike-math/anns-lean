module

public import ANNS.ChapterIII.BundleCurrentForms

/-! # ANNS III.2.114. The Dolbeault–Grothendieck lemma for all bundle-valued currents -/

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

open Plurisubharmonic.PotentialCurrent

namespace Display

variable (a : P.Display)

theorem current_ext {v w : P.CurrentForm a.base p q}
    (he : v.val ⟨a,le_rfl⟩ = w.val ⟨a,le_rfl⟩) : v = w := by
  apply CurrentForm.ext
  intro b hb i
  rw [CurrentForm.change v b a hb le_rfl hb,CurrentForm.change w b a hb le_rfl hb,he]

def assembleCurrent (S : DistributionColumn a.domain r)
    (hs : ∀ i,S i ∈ forms (Current a.domain) a.dim p q) : P.CurrentForm a.base p q :=
  ⟨fun b ↦ b.val.transformCurrent a b.property S,
    fun b c _ hc h ↦ (b.transformCurrent_comp c a h hc S).symm,
    fun b hb ↦ b.transformCurrent_degree a hb hs⟩

theorem assembleCurrent_column (S : DistributionColumn a.domain r)
    (hs : ∀ i,S i ∈ forms (Current a.domain) a.dim p q) :
    (a.assembleCurrent S hs).val ⟨a,le_rfl⟩ = S := a.transformCurrent_self S

end Display

namespace Display

open Bidegree.WithFrame.Connection

variable (a : P.Display)

theorem smaller_current (hx : x ∈ a.base) :
    ∃ T : Opens X,x ∈ (a.cut T).base ∧
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (Current a.domain) a.dim p (q+1),onCurrents a.domain .anti u = 0 →
        ∃ v ∈ forms (Current (a.cut T).domain) a.dim p q,
          onCurrents (a.cut T).domain .anti v = restrict (a.cut_domain_le T) u := by
  obtain ⟨D,hd,h,he⟩ := current_local_exact (a.to_domain hx)
  obtain ⟨T,hT,rfl⟩ := a.cut_domain_exists h hx hd
  exact ⟨T,hT,he⟩

theorem current_primitive (ha : a.base ≤ U) (hx : x ∈ a.base) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∀ ⦃p q : ℕ⦄,∀ u : P.CurrentForm U p (q+1),
      P.currentDbar U p (q+1) u = 0 →
      ∃ v : P.CurrentForm W p q,P.currentDbar W p q v = P.restrictCurrent p (q+1) h u := by
  obtain ⟨T,hT,hl⟩ := a.smaller_current hx
  refine ⟨(a.cut T).base,hT,(a.cut_le T).trans ha,?_⟩
  intro p q u hu
  have hz (i : Fin r) : onCurrents a.domain .anti (u.val ⟨a,ha⟩ i) = 0 := by
    rw [← P.current_coordinate u a ha i,hu]
    rfl
  choose v hv he using fun i ↦ hl _ (u.degree a ha i) (hz i)
  refine ⟨(a.cut T).assembleCurrent v (p := p) (q := q) hv,(a.cut T).current_ext ?_⟩
  funext i
  rw [P.current_coordinate,(a.cut T).assembleCurrent_column]
  change onCurrents (a.cut T).domain .anti (v i) = u.val ⟨a.cut T,(a.cut_le T).trans ha⟩ i
  rw [u.change (a.cut T) a _ ha (a.cut_le T),a.transformCurrent_cut]
  exact he i

end Display

/-- III.2.114, current version. the common smaller neighborhood does not depend
on the bidegree or the particular section. -/
theorem lemma_2_114 (P : Presentation A V r) (hx : x ∈ U) :
    ∃ W : Opens X,x ∈ W ∧ ∃ h : W ≤ U,∀ ⦃p q : ℕ⦄,∀ u : P.CurrentForm U p (q+1),
      P.currentDbar U p (q+1) u = 0 →
      ∃ v : P.CurrentForm W p q,P.currentDbar W p q v = P.restrictCurrent p (q+1) h u := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  exact (a.cut U).current_primitive (a.cut_in U) ⟨ha,hx⟩


end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
