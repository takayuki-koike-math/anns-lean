module

public import ANNS.ChapterII.FreeGermsEquivalence

/-! # ANNS II.3.103, Stacks 01C6. Detect local freeness by sections forming bases on all stalks of one neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


def generators (D : X → Opens X) (hd : ∀ x, x ∈ D x) (I : X → Type u)
    (p : ∀ x, FrameGerms.Data M (D x) (I x)) : LocalGeneratorsData.{u} M where
  I := X
  X := D
  coversTop := (Opens.coversTop_iff _ _).mpr (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hd x⟩)
  generators x := (free.generatingSections (I x)).ofEpi (localBasis (p x)).inv

theorem locally_free (D : X → Opens X) (hd : ∀ x, x ∈ D x) (I : X → Type u)
    (p : ∀ x, FrameGerms.Data M (D x) (I x)) : Modules.LocallyFree M := by
  have : (generators (M := M) D hd I p).IsLocallyFreeData := by
    constructor
    intro i
    dsimp only [generators]
    rw [GeneratingSections.ofEpi_π]
    infer_instance
  exact (generators (M := M) D hd I p).isLocallyFree

theorem locally_free_iff :
    Modules.LocallyFree M ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∃ I : Type u, Nonempty (FrameGerms.Data M U I) := by
  constructor
  · rintro ⟨q,hq⟩ x
    have h : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
    obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [h]; trivial)
    exact ⟨_,hx,_,⟨data (Modules.localBasis q i)⟩⟩
  · intro h
    choose D hd I p using h
    exact locally_free D hd I (fun x ↦ (p x).some)

theorem basis_iff (v : I → sec M U) :
    (∃ e : M.over U ≅ localFree U I, ∀ i, StalkBasis.generator e le_rfl i = v i) ↔
      ∀ (x : X) (hx : x ∈ U), ∃ b : Module.Basis I (X.presheaf.stalk x) (stalk M x),
        ∀ i, b i = germ M hx (v i) := by
  constructor
  · rintro ⟨e,he⟩ x hx
    exact ⟨(data e).atPoint x hx,fun i ↦ ((data e).agree x hx i).trans
      (congrArg (germ M hx) (he i))⟩
  · intro h
    choose b hb using h
    let p : FrameGerms.Data M U I := ⟨v,b,hb⟩
    exact ⟨localBasis p,fun i ↦ (generator p le_rfl i).trans (Framing.resM_id _)⟩

end ANNS.ChapterII.Ringed.FreeGerms
