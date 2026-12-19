module

public import ANNS.ChapterIII.DolbeaultCompactSupports
public import ANNS.ChapterIII.OmegaDolbeault

/-! # ANNS III.2.115. Compactly supported holomorphic sections and the encoding -/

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

def sectionsC : Submodule ℂ (P.HolSections ⊤) where
  carrier := {s | ∃ L : Compacts X, ∀ x ∉ (L : Set X), s.val ⟨x,trivial⟩ = 0}
  zero_mem' := ⟨⟨∅,isCompact_empty⟩,fun _ _ ↦ rfl⟩
  add_mem' {s t} hs ht := by
    obtain ⟨L,hl⟩ := hs
    obtain ⟨M,hm⟩ := ht
    refine ⟨⟨(L : Set X) ∪ M,L.isCompact.union M.isCompact⟩,fun x hx ↦ ?_⟩
    change s.val ⟨x,trivial⟩ + t.val ⟨x,trivial⟩ = 0
    rw [hl _ (fun h ↦ hx (Or.inl h)),hm _ (fun h ↦ hx (Or.inr h)),add_zero]
  smul_mem' c s hs := by
    obtain ⟨L,hl⟩ := hs
    refine ⟨L,fun x hx ↦ ?_⟩
    change c • s.val ⟨x,trivial⟩ = 0
    rw [hl _ hx,smul_zero]

variable {P} [T2Space X]

theorem sectionsC_iff (v : P.HolSections ⊤) :
    v ∈ sectionsC P ↔ ∃ L : Compacts X,
      P.resHol (show (⟨(L : Set X)ᶜ,L.isCompact.isClosed.isOpen_compl⟩ :
        Opens X) ≤ ⊤ from le_top) v = 0 := by
  apply exists_congr
  intro L
  constructor
  · intro h
    exact Subtype.ext (funext fun x ↦ h x.val x.property)
  · exact fun h x hx ↦ congrFun (congrArg Subtype.val h) ⟨x,hx⟩

variable [SigmaCompactSpace X] (b : A.Pure n)

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable (C : P.Encoding Q p)

theorem toForm_compact (v : Q.HolSections ⊤) :
    C.toForm ⊤ v ∈ compactA P b p 0 ↔ v ∈ sectionsC Q := by
  rw [compactA_iff,sectionsC_iff]
  apply exists_congr
  intro L
  rw [← C.natural]
  exact map_eq_zero_iff _ (C.toForm_injective _)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
