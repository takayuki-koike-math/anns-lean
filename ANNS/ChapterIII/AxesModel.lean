module

public import ANNS.ChapterIII.StalkToGerm
public import ANNS.ChapterIII.CompareIdeals
public import ANNS.ChapterIII.TransportModeledAt
public import Oka.CoordinateKernel

/-! # ANNS III.2.31(iii). The two-dimensional crossing as an actual coherent quotient -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace Node

open Atlas


abbrev A := plain 2

abbrev coord (i : Fin 2) : A.Ring ⊤ :=
  A.ofGood ⊤ (fun z ↦ z i) (fun _ _ ↦ plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord i _))

def equation : A.Ring ⊤ := coord 0 * coord 1

def J : DefiningIdeal A.object :=
  DefiningIdeal.generated (R := A.object) (fun _ : Fin 1 ↦ equation)

theorem coherent : J.IsCoherent := DefiningIdeal.generated_coherent _ A.coherent

theorem space : IsComplexSpace J.object := J.isComplexSpace A.manifold coherent.1

def axis (i : Fin 2) : Set (H 2) := {z | z i = 0}

theorem support : J.support = axis 0 ∪ axis 1 := by
  apply Set.ext
  intro (p : H 2)
  rw [J,DefiningIdeal.generated_support]
  have e : A.object.value (U := ⊤) ⟨p,trivial⟩ equation = p 0 * p 1 :=
    Atlas.value equation ⟨p,trivial⟩
  exact ⟨fun h ↦ mul_eq_zero.mp (e.symm.trans (h 0)),fun h _ ↦ e.trans (mul_eq_zero.mpr h)⟩

def origin : J.base := ⟨(0 : H 2),by rw [support]; exact Or.inl rfl⟩

def parameter (p : H 2) (i : Fin 2) : LocalRing A.object p :=
  A.object.space.presheaf.germ ⊤ p trivial (coord i)

theorem parameter_value (p : H 2) (i : Fin 2) :
    A.object.germValue p (parameter p i) = p i :=
  Atlas.value (coord i) ⟨p,trivial⟩

theorem node_ideal (p : H 2) : J.atPoint p = Ideal.span {parameter p 0 * parameter p 1} := by
  rw [J,DefiningIdeal.generated_germs,Set.range_const]
  exact congrArg (fun a ↦ Ideal.span {a})
    (map_mul (A.object.space.presheaf.germ ⊤ p trivial).hom (coord 0) (coord 1))

end Node

end ANNS.ChapterIII.ComplexGeometry
