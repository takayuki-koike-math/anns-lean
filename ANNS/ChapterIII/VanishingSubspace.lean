module

public import ANNS.ChapterIII.ClosedUniversal
public import ANNS.ChapterIII.RadicalGerms
public import ANNS.ChapterIII.SubmanifoldRestriction

/-! # ANNS III.2.28. The closed model of an analytic set and the submanifold comparison -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

def vanishing (A : Atlas X) (S : Set X) : DefiningIdeal A.object := ⟨A.ideal S⟩

theorem vanishing_coherent (h : A.AnalyticSubset S) : (A.vanishing S).IsCoherent :=
  coherent_ideal h

theorem vanishing_atPoint (A : Atlas X) (S : Set X) (p : X) :
    (A.vanishing S).atPoint p = A.idealStalk S p := rfl

theorem vanishing_support (h : A.AnalyticSubset S) : (A.vanishing S).support = S :=
  Set.ext fun _ ↦ analytic_ideal_support h

end Atlas

namespace IsSubmanifold

variable {A : Atlas X} {S : Set X} (h : IsSubmanifold A S)

theorem presentation : ClosedEmbedding.Presentation h.inclusionMap :=
  ⟨h.closed.isClosedEmbedding_subtypeVal,h.local_lifts⟩

theorem inclusion_ker (U : Opens A.object.space) (s : Sections A.object.space U) :
    h.inclusionMap.val.c.app (op U) s = 0 ↔ s ∈ (A.vanishing S).onOpen U :=
  (RingHom.mem_ker (f := h.restriction U)).symm.trans (h.kernel_iff s)

def closedIso : h.atlas.object ≅ (A.vanishing S).object :=
  (A.vanishing S).identify h.presentation h.inclusion_ker

theorem closedIso_comp :
    h.closedIso.hom ≫ (A.vanishing S).inclusionMap = h.inclusionMap :=
  (A.vanishing S).identify_comp h.presentation h.inclusion_ker

theorem closedIso_base (p : S) :
    (A.vanishing S).j (h.closedIso.hom.val.base p) = p.val :=
  congrArg (fun g : h.atlas.object ⟶ A.object ↦ g.val.base p) h.closedIso_comp

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
