module

public import ANNS.ChapterIII.RealConstants

/-! # ANNS III.2.22. Exactness at the two sheaves of real forms -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

def constantSequence : ShortComplex (AbSheaf X) :=
  ShortComplex.mk P.constants (P.toClosed 0) (by
    ext U c
    change RealSections U.unop at c
    let h : P.SmoothReal U.unop _ := SmoothReal.of_local (extended_local c)
    exact Subtype.ext (h.closed_local (extended_local c)))

theorem constant_exact : P.constantSequence.Exact ∧ Mono P.constantSequence.f := by
  refine Transition.exact_of_sections _ (fun U ↦ P.constants_inj U.unop) ?_
  intro U v h
  exact P.constants_kernel v (congrArg (fun x : P.ClosedReal U.unop 1 ↦ x.val) h)

theorem differential_exact (k : ℕ) :
    (P.differentialSequence k).Exact ∧ Mono (P.differentialSequence k).f := by
  refine Transition.exact_of_sections _ (fun U a b h ↦ Subtype.ext h) ?_
  intro U v h
  exact ⟨⟨v,congrArg (fun x : P.ClosedReal U.unop (k+1) ↦ x.val) h⟩,rfl⟩

def LocallyExact (k : ℕ) : Prop :=
  ∀ (U : Opens X) (v : P.ClosedReal U (k+1)) x, x ∈ U →
    ∃ (T : Opens X) (_ : x ∈ T) (e : T ≤ U) (w : P.RealForms T k),
      P.closedD T k w = P.closedRes (k+1) e v

theorem LocallyExact.epi {P : Presentation A V r} (h : P.LocallyExact k) :
    Epi (P.toClosed k) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U v x hx
  obtain ⟨T,hxT,e,w,hw⟩ := h U v x hx
  exact ⟨T,e,⟨w,hw⟩,hxT⟩


theorem constant_short (h : P.LocallyExact 0) : P.constantSequence.ShortExact :=
  ShortComplex.ShortExact.mk' P.constant_exact.1 P.constant_exact.2 h.epi

theorem differential_short (h : P.LocallyExact k) :
    (P.differentialSequence k).ShortExact :=
  ShortComplex.ShortExact.mk' (P.differential_exact k).1 (P.differential_exact k).2 h.epi

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
