module

public import ANNS.ChapterIII.ColumnChart
public import ANNS.ChapterIII.FormGluing
public import ANNS.ChapterIII.SmoothDbar
public import ANNS.ChapterIII.Formula93

/-! # ANNS III.2.115. Countable framed charts and smooth coefficient spaces as in I.6.41 -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

variable (P)

structure Cover where
  I : Type
  count : Countable I
  chart : I → P.Display
  covers : ∀ x : X, ∃ j, x ∈ (chart j).base

theorem exists_cover [SigmaCompactSpace X] : Nonempty (Cover P) := by
  obtain ⟨D,hd,he⟩ := isLindelof_univ.elim_countable_subcover
    (fun a : P.Display ↦ (a.base : Set X)) (fun a ↦ a.base.isOpen)
    (fun x _ ↦ mem_iUnion.mpr (P.displays_cover x))
  refine ⟨D,hd.to_subtype,Subtype.val,fun x ↦ ?_⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (he (mem_univ x))
  exact ⟨⟨a,ha⟩,hx⟩

def canonical [SigmaCompactSpace X] : Cover P := (exists_cover P).some

variable {P} (a : P.Display)

abbrev smooth := ANNS.SmoothFunctions.Space a.domain.isOpen (openCompactCover a.domain.isOpen)

abbrev Coeff (p q : ℕ) := Fin r → Index p a.dim → Index q a.dim → smooth a

namespace Cover

variable (C : Cover P)

instance : Countable C.I := C.count

theorem cover_top : (⨆ j,(C.chart j).base) = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr (C.covers x)

abbrev Family (p q : ℕ) := ∀ j : C.I, Coeff (C.chart j) p q

instance family_complete (p q : ℕ) : CompleteSpace (C.Family p q) := by
  let : ∀ j, CompleteSpace (smooth (C.chart j)) := fun j ↦
    completeSpace _ _ (openCompactCover_locally (C.chart j).domain.isOpen)
  infer_instance

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
