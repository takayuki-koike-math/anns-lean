module

public import ANNS.ChapterIII.ColumnChart

/-! # ANNS III.2.19. Smooth scalar functions and local sections in a frame. -/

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

open Bidegree.WithFrame.Connection

namespace Display

variable {P} (a b c : P.Display)

theorem local_smooth (u : Scalar a.domain) :
    P.SmoothOn a.base (u.val ∘ a.e) := by
  intro b z hz
  have hs := (b.val.substitution a b.property)
  exact ((scalar_smooth u (hs.map hz)).comp z
    (((hs.analytic _ hz).contDiffAt).restrict_scalars ℝ)).contDiffWithinAt

theorem local_read (u : Scalar a.domain) :
    (a.local_smooth u).read ⟨a,le_rfl⟩ = u := by
  apply scalar_ext
  intro z hz
  rw [SmoothOn.read_eq _ _ hz]
  exact congrArg u.val (a.e.right_inv hz.1)

theorem local_mul (u : Scalar a.domain) (s : Sections a.domain r) :
    a.localSection (u • s) = (a.local_smooth u).mul (a.localSection s) := by
  apply a.form_ext
  change _ = front (scalar a.domain ((a.local_smooth u).read ⟨a,le_rfl⟩))
    ((a.localSection s).val ⟨a,le_rfl⟩)
  rw [a.local_read,a.localSection_apply,a.localSection_apply,section_mul]

theorem local_full (v : P.Form a.base 0 0) :
    ∃ s : Sections a.domain r, a.localSection s = v := by
  obtain ⟨s,e,_⟩ := P.section_column v ⟨a,le_rfl⟩
  exact ⟨s,a.form_ext ((a.localSection_apply s).trans e)⟩

theorem local_injective : Function.Injective a.localSection := by
  intro u v h
  have e := (a.localSection_apply u).symm.trans
    ((congrArg (fun w : P.Form a.base 0 0 ↦ w.val ⟨a,le_rfl⟩) h).trans (a.localSection_apply v))
  exact funext fun i ↦ scalar_inj (show scalar _ (u i) = scalar _ (v i) from congrFun e i)

def sectionChart : Sections a.domain r ≃ₗ[ℂ] P.Form a.base 0 0 :=
  LinearEquiv.ofBijective _ ⟨a.local_injective,a.local_full⟩

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
