module

public import ANNS.ChapterII.FreeFamilyGenerate

/-! # ANNS II.3.103, Stacks 01C6. Relate mathlib finite type to simultaneous local generation at the stalks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


def Generates (v : I → sec M U) : Prop :=
  ∀ (x : X) (hx : x ∈ U), Submodule.span (X.presheaf.stalk x)
    (Set.range (fun i ↦ germ M hx (v i))) = ⊤

theorem generates_iff (v : I → sec M U) :
    Generates v ↔ Epi ((equiv M U I).symm v) := by
  rw [epi_iff]
  change Generates v ↔ Generates (equiv M U I ((equiv M U I).symm v))
  rw [Equiv.apply_symm_apply]

theorem finite_stalk (h : M.IsFiniteType) (x : X) :
    Module.Finite (X.presheaf.stalk x) (stalk M x) := by
  obtain ⟨q,hq⟩ := h.exists_localGeneratorsData
  have ht : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [ht]; trivial)
  have := hq.isFiniteType i
  exact finite (q.generators i).π hx

def localGenerators (D : X → Opens X) (hd : ∀ x, x ∈ D x) (I : X → Type u)
    (a : ∀ x, I x → sec M (D x)) (ha : ∀ x, Generates (a x)) : LocalGeneratorsData.{u} M where
  I := X
  X := D
  coversTop := (Opens.coversTop_iff _ _).mpr (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hd x⟩)
  generators x :=
    let g := (equiv M (D x) (I x)).symm (a x)
    letI : Epi g := (generates_iff (a x)).mp (ha x)
    (free.generatingSections (I x)).ofEpi g

theorem finiteType_iff :
    M.IsFiniteType ↔ ∀ x : X, ∃ D : Opens X, x ∈ D ∧
      ∃ I : Type u, Finite I ∧ ∃ v : I → sec M D, Generates v := by
  constructor
  · intro h x
    obtain ⟨q,hq⟩ := h.exists_localGeneratorsData
    have ht : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
    obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [ht]; trivial)
    exact ⟨_,hx,_,(hq.isFiniteType i).finite,family (q.generators i).π,
      (epi_iff (q.generators i).π).mp inferInstance⟩
  · intro h
    choose D hd I hi v hv using h
    constructor
    refine ⟨localGenerators (M := M) D hd I v hv,?_⟩
    constructor
    intro i
    constructor
    exact hi i

end ANNS.ChapterII.Ringed.FreeGerms.Family
