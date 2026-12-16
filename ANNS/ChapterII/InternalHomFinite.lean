module

public import ANNS.ChapterII.InternalHomCoordinates
public import ANNS.ChapterII.InternalHomCover
public import ANNS.ChapterII.InternalHomTensorChart

/-! # ANNS II.3.103, II.3.108. Equivalence with the finite local generator data of II.3.103 and mathlib. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open Twist.LocalCoordinates
variable {I : Type u}

open SheafOfModules
attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

def Chart.localBasis [Finite I] (e : Chart M U I) : M.over U ≅ free I :=
  let F := copies U I
  e.trivialization ≪≫ (biproduct.isoProduct F).symm ≪≫ biproduct.isoCoproduct F

structure Frames (M : Modules.Mod X) where
  D : X → Opens X
  cover : iSup D = ⊤
  index : X → Type u
  finite : ∀ x, Finite (index x)
  atPoint : ∀ x, Chart M (D x) (index x)

namespace Frames
variable (b : Frames M)
attribute [local instance] finite

def data : LocalGeneratorsData.{u} M where
  I := X
  X := b.D
  coversTop := (Opens.coversTop_iff _ _).mpr b.cover
  generators x := (free.generatingSections (b.index x)).ofEpi (b.atPoint x).localBasis.inv

theorem locallyFree : b.data.IsLocallyFreeData := by
  constructor
  intro i
  dsimp only [data]
  rw [GeneratingSections.ofEpi_π]
  infer_instance

theorem finiteType : b.data.IsFiniteType := by
  constructor
  intro i
  constructor
  exact b.finite i

include b in
theorem finiteLocallyFree : FiniteLocallyFree M :=
  ⟨b.data,b.locallyFree,b.finiteType⟩

theorem rank {r : ℕ} (e : ∀ x, b.index x ≃ Fin r) : Rank M r :=
  ⟨b.data,b.locallyFree,fun x ↦ ⟨e x⟩⟩

end Frames

theorem finite_of_framed (h : IsFramed M) : FiniteLocallyFree M := by
  obtain ⟨D,hd,e⟩ := cover h
  choose I hI g using e
  exact (Frames.mk D hd I hI (fun x ↦ (g x).some)).finiteLocallyFree

theorem finite_iff : FiniteLocallyFree M ↔ IsFramed M := ⟨framed,finite_of_framed⟩

theorem dual_finite (h : FiniteLocallyFree M) : FiniteLocallyFree (dual M) :=
  finite_of_framed (dual_framed (framed h))

end ANNS.ChapterII.Ringed.InternalHom
