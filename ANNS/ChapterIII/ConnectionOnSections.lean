module

public import ANNS.ChapterIII.ChartScalarSections
public import ANNS.ChapterIII.SmoothFieldEquiv

/-! # ANNS III.2.19. The Leibniz operator over all open sets in Definition III.2.19. -/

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

/-- Definition III.2.19 in terms of the action on smooth sections over
open sets. Locality is expressed by commutation with restrictions. -/
structure SectionConnection where
  op : ∀ U : Opens X, P.Form U 0 0 →ₗ[ℂ] P.One U
  natural : ∀ {T U : Opens X} (h : T ≤ U) v,
    P.restrictMixed h (op U v).val = (op T (P.restrictForm 0 0 h v)).val
  leibniz : ∀ {U : Opens X} {f : X → ℂ} (hf : P.SmoothOn U f) s,
    (op U (hf.mul s)).val =
      hf.form.exterior.wedge (P.asMixed U 0 0 s) + hf.form.wedge (op U s).val

variable {P}

def Connection.onSections (B : P.Connection) : P.SectionConnection where
  op := B.connection
  natural _ _ := rfl
  leibniz hf s := B.leibniz hf s

namespace SectionConnection

variable (L : P.SectionConnection) (a b : P.Display)

theorem ext {L M : P.SectionConnection} (h : ∀ U s, L.op U s = M.op U s) : L = M := by
  have he : L.op = M.op := funext fun U ↦ LinearMap.ext (h U)
  cases L; cases M; cases he; rfl

def toColumn : P.One a.base →ₗ[ℂ] Column a.domain r :=
  (LinearEquiv.toLinearMap a.columnEquiv.symm).comp (P.oneForms a.base).subtype

def read : Operator a.domain r where
  D := (toColumn a).comp ((L.op a.base).comp a.localSection)
  one u i := (L.op a.base (a.localSection u)).property ⟨a,le_rfl⟩ i
  leibniz u v := by
    change (L.op a.base (a.localSection (u • v))).val.val ⟨a,le_rfl⟩ = _
    rw [a.local_mul,L.leibniz]
    change front (d (direction a.domain) (scalar a.domain
        ((a.local_smooth u).read ⟨a,le_rfl⟩))) ((a.localSection v).val ⟨a,le_rfl⟩) +
      front (scalar a.domain ((a.local_smooth u).read ⟨a,le_rfl⟩))
        ((L.op a.base (a.localSection v)).val.val ⟨a,le_rfl⟩) = _
    rw [a.local_read,a.localSection_apply]
    rfl

theorem read_eq (u : Sections a.domain r) :
    (L.read a).D u = (L.op a.base (a.localSection u)).val.val ⟨a,le_rfl⟩ := rfl

theorem agrees (h : a.base ≤ b.base) :
    Agrees (a.substitution b h) (a.transitionMatrix b h) (L.read a) (L.read b) := by
  intro u
  rw [L.read_eq a,L.read_eq b,← a.restrict_localSection b h u,← L.natural h]
  exact (P.mixed_change (L.op b.base (b.localSection u)).val a b h le_rfl h).trans
    (a.transition_eq b h _)

def connection : P.Connection where
  localOp := L.read
  agrees := L.agrees

end SectionConnection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
