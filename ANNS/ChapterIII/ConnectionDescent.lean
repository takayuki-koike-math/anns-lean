module

public import ANNS.ChapterIII.ConnectionMatrixEquiv

/-! # ANNS III.2.19. The change-of-frame equation is forced by the operator on sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

variable {h : Substitution F U V} {g : Functions U r r} {A : Operator U r} {B : Operator V r}

def sectionChange (h : Substitution F U V) (g : Functions U r r) (u : Sections V r) :
    Sections U r := g *ᵥ (h.scalarMap ∘ u)

theorem sectionChange_eq (h : Substitution F U V) (g : Functions U r r) (u : Sections V r) :
    sectionColumn U r (sectionChange h g u) =
      includeM U r g *ᵥ pullC h r (sectionColumn V r u) := by
  have he : scalarColumn (h.scalarMap ∘ u) = pullC h r (sectionColumn V r u) :=
    funext fun i ↦ (pull_scalar h (u i)).symm
  rw [← he]
  exact (action_scalar g (h.scalarMap ∘ u)).symm

def Agrees (h : Substitution F U V) (g : Functions U r r)
    (A : Operator U r) (B : Operator V r) : Prop :=
  ∀ u, A.D (sectionChange h g u) = includeM U r g *ᵥ pullC h r (B.D u)

theorem agrees_iff :
    Agrees h g A B ↔ Gauge h (includeM U r g) A.matrix B.matrix := by
  constructor
  · intro e
    apply gauge_of_sections (includeM_degree g)
    intro i
    have he := e (Pi.single i 1)
    rw [A.local_formula,B.local_formula,sectionChange_eq,section_basis] at he
    exact he
  · intro e u
    rw [A.local_formula,B.local_formula,sectionChange_eq,e.operate (includeM_degree g)]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
