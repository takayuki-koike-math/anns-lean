module

public import ANNS.ChapterIII.DolbeaultClassRepresentatives
public import ANNS.ChapterIII.LineBundleClasses

/-! # ANNS III.2.116. Dolbeault isomorphism for Ωᵖ(E) over the field ℂ, for both supports -/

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

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

abbrev scalar (A : Atlas X) (p q : ℕ) := Dol (Line.trivial A).data p q

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) (E : Object A r) (p q : ℕ)

abbrev scalarC := Dolc (Line.trivial A).data b p q

abbrev omega := (Tangent.valued b p E).data

def dolbeaultIso : Dol E.data p q ≃ₗ[ℂ] sheafH (omega b E p) q :=
  formsToSheaf b (Tangent.omegaEncoding b p E) q

def dolbeaultIsoC : Dolc E.data b p q ≃ₗ[ℂ] sheafHc (omega b E p) q :=
  formsToSheafC b (Tangent.omegaEncoding b p E) q

def currentIso : DolK E.data p q ≃ₗ[ℂ] sheafH (omega b E p) q :=
  currentsToSheaf b (Tangent.omegaEncoding b p E) q

def currentIsoC : DolKc E.data b p q ≃ₗ[ℂ] sheafHc (omega b E p) q :=
  currentsToSheafC b (Tangent.omegaEncoding b p E) q

/-- Both inclusions are isomorphisms and induce the same comparison with Ωᵖ(E). -/
theorem theorem_2_116 :
    (Function.Bijective (inclusion E.data p q) ∧
      ∀ v, currentIso b E p q (inclusion E.data p q v) = dolbeaultIso b E p q v) ∧
    (Function.Bijective (inclusionC E.data b p q) ∧
      ∀ v, currentIsoC b E p q (inclusionC E.data b p q v) = dolbeaultIsoC b E p q v) := by
  refine ⟨⟨?_,ordinary_triangle b (Tangent.omegaEncoding b p E) q⟩,
    ⟨?_,support_triangle b (Tangent.omegaEncoding b p E) q⟩⟩
  · exact funext (inclusion_eq E.data b p q) ▸ (toCurrents E.data b p q).bijective
  · exact funext (inclusionC_eq E.data b p q) ▸ (toCurrentsC E.data b p q).bijective

theorem forget_omega (v : Dolc E.data b p q) :
    dolbeaultIso b E p q (discard E.data b p q v) =
      (LocalDeRham.Vector.forget (TopCat.of X) q).app (omega b E p).sectionSheaf
        (dolbeaultIsoC b E p q v) :=
  discard_forms b (Tangent.omegaEncoding b p E) q v

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
