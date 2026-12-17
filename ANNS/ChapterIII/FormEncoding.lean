module

public import ANNS.ChapterIII.ClosedRepresentatives
public import ANNS.ChapterIII.HolomorphicSectionSpace

/-! # ANNS III.2.17. A local criterion for identifying a concrete holomorphic bundle with ker ∂̄. -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

/-- Fiber coordinates in an arbitrary holomorphic chart and frame. Fullness
and the test for holomorphic dependence suffice on a basis of open sets. -/
structure Encoding (p : ℕ) where
  read : (a : P.Display) → (x : X) → W x →ₗ[ℂ] (Fin r → Bidegree.Alg a.dim)
  degree : ∀ (a : P.Display) (x : X), x ∈ a.base → ∀ w i, ofType p 0 (read a x w i)
  transform : ∀ (a b : P.Display) (x : X), x ∈ a.base → x ∈ b.base → ∀ w i,
    read a x w i = ∑ j, a.coefficient b i j x •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (read b x w j)
  adapted : P.Display → Prop
  cover : ∀ (U : Opens X), ∀ x ∈ U, ∃ a : P.Display, x ∈ a.base ∧ a.base ≤ U ∧ adapted a
  injective : ∀ (a : P.Display), adapted a → ∀ x ∈ a.base, Function.Injective (read a x)
  full : ∀ (a : P.Display), adapted a → ∀ x ∈ a.base, ∀ f : Fin r → Bidegree.Alg a.dim, (∀ i, ofType p 0 (f i)) →
    ∃ w, read a x w = f
  good : ∀ (a : P.Display), adapted a → ∀ x ∈ a.base, ∀ u : ∀ y, W y,
    Q.Good u x ↔ ∀ i, ∀ d : Bidegree.Alg a.dim →ₗ[ℂ] ℂ,
      A.Good (fun y ↦ d (read a y (u y) i)) x

abbrev Kernel (U : Opens X) (p : ℕ) := ↥(LinearMap.ker (P.dbar U p 0))

namespace Encoding

variable {P Q} (C : P.Encoding Q p)

def values (s : Q.HolSections U) : P.Values :=
  fun a x ↦ C.read a x (Presentation.extend s.val x)

theorem closedValues (s : Q.HolSections U) : P.ClosedValues U p (C.values s) where
  degree a x hx _ i := C.degree a x hx _ i
  transform a b x hx hy _ i := C.transform a b x hx hy _ i
  regular x hx := by
    obtain ⟨a,ha,hu,h⟩ := C.cover U x hx
    exact ⟨a,ha,hu,fun y hy ↦ (C.good a h y hy _).mp
      ((Q.section_iff _).mp s.property y (hu hy))⟩

def realize (s : Q.HolSections U) : P.Kernel U p :=
  ⟨(C.closedValues s).assemble.choose,(C.closedValues s).assemble.choose_spec.1⟩

theorem realize_apply (s : Q.HolSections U) (a : P.Display) (hx : x ∈ a.base)
    (hu : x ∈ U) (i : Fin r) :
    Form.point (C.realize s).val a x i = C.read a x (s.val ⟨x,hu⟩) i := by
  exact ((C.closedValues s).assemble.choose_spec.2 a x hx hu i).trans
    (congrArg (fun w ↦ C.read a x w i) (Presentation.extend_eq s.val ⟨x,hu⟩))

end Encoding

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
