module

public import ANNS.ChapterII.HomGermInverse
public import ANNS.ChapterII.FreeGermsFinite
public import ANNS.ChapterII.FrameGermsChart

/-! # ANNS II.3.103 and II.3.108. Finite section families as local homomorphisms from a free sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomGerm

open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf atOpen compose ofHom)
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V D T : Opens X} {M N P : Modules.Mod X} {x : X}

open SheafOfModules Descent.Twist
variable {I : Type u} [Fintype I]

abbrev source (X : RingedSpace.{u}) (I : Type u) : Modules.Mod X := free I

def standard (U : Opens X) (I : Type u) : FrameGerms.Data (source X I) U I :=
  FreeGerms.data (Modules.localBasis (free.generatingSections I).localGeneratorsData U)

theorem finite (X : RingedSpace.{u}) (I : Type u) [Fintype I] :
    FiniteLocallyFree (source X I) :=
  (free_rank I (Fintype.equivFin I)).finite

def columns (v : I → sec M U) : sec (homSheaf (source X I) M) U :=
  (standard U I).chart.assemble le_rfl v

theorem columns_value (v : I → sec M U) (hx : x ∈ U) (i : I) :
    value (columns v) hx ((standard U I).atPoint x hx i) = germ M hx (v i) := by
  have he := (standard U I).chart.assemble_basis le_rfl v i
  rw [FrameGerms.Data.chart_basis,Framing.resM_id] at he
  rw [FrameGerms.Data.agree,value,StalkHom.action_germ]
  exact congrArg (germ M hx) he

theorem columns_bijective (v : I → sec M U) (hx : x ∈ U)
    (b : Module.Basis I (X.presheaf.stalk x) (stalk M x)) (he : ∀ i, b i = germ M hx (v i)) :
    Function.Bijective (value (columns v) hx) := by
  let a := (standard U I).atPoint x hx
  have eq : value (columns v) hx = (a.equiv b (Equiv.refl I)).toLinearMap := by
    apply a.ext
    intro i
    rw [columns_value,← he,LinearEquiv.coe_coe,Module.Basis.equiv_apply]
    rfl
  rw [eq]
  exact (a.equiv b (Equiv.refl I)).bijective

end ANNS.ChapterII.Ringed.HomGerm
