module

public import ANNS.ChapterII.CompactFrechetTopology

/-! # ANNS II.3.118. Prescribe the topology only on the intersections in use. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

open Topology
open scoped Classical
universe u
variable {X : TopCat.{u}} {ι κ : Type u} {Z : Set X} {F : AbSheaf X} {L : Opens X → Prop}


/-- A sheaf of complex vector spaces, before any choice of section topologies. -/
structure Scalars {X : TopCat.{u}} (F : AbSheaf X) where
  modC : ∀ D : Opens X, Module ℂ (S F.obj D)
  smul : ∀ {D E : Opens X} (h : D ≤ E) (z : ℂ) (x : S F.obj E),
    res F.obj h (z • x) = z • res F.obj h x

/-- Uniformities are specified only on the chosen opens; no covering or
    intersection closure of that family is required. -/
structure OnOpens {X : TopCat.{u}} (F : AbSheaf X) (L : Opens X → Prop) where
  unif : ∀ D, L D → UniformSpace (S F.obj D)
  group : ∀ D (h : L D), letI := unif D h; IsUniformAddGroup (S F.obj D)
  cont : ∀ {D E : Opens X} (d : L D) (e : L E) (h : D ≤ E),
    letI := unif D d
    letI := unif E e
    Continuous (res F.obj h)

namespace OnOpens

variable (p : OnOpens F L)

abbrev Parts (L : Opens X → Prop) (D : Opens X) :=
  {U : Opens X // L U ∧ U ≤ D}

def record (F : AbSheaf X) (L : Opens X → Prop) (D : Opens X) :
    S F.obj D →+ ∀ U : Parts L D, S F.obj U.val :=
  AddMonoidHom.pi (fun U ↦ res F.obj U.property.2)

@[instance_reducible]
def product (D : Opens X) : UniformSpace (∀ U : Parts L D, S F.obj U.val) :=
  let : ∀ U : Parts L D, UniformSpace (S F.obj U.val) := fun U ↦ p.unif _ U.property.1
  Pi.uniformSpace _

theorem product_group (D : Opens X) :
    letI := p.product D
    IsUniformAddGroup (∀ U : Parts L D, S F.obj U.val) := by
  let : ∀ U : Parts L D, UniformSpace (S F.obj U.val) := fun U ↦ p.unif _ U.property.1
  let : ∀ U : Parts L D, IsUniformAddGroup (S F.obj U.val) := fun U ↦ p.group _ U.property.1
  exact inferInstanceAs (IsUniformAddGroup (∀ U : Parts L D, S F.obj U.val))

@[instance_reducible]
def initial (D : Opens X) := UniformSpace.comap (record F L D) (p.product D)

theorem initial_group (D : Opens X) :
    letI := p.initial D
    IsUniformAddGroup (S F.obj D) := by
  let := p.product D
  have := p.product_group D
  exact IsUniformAddGroup.comap (record F L D)

end OnOpens

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
