module

public import ANNS.ChapterII.TensorStalkPoint

/-! # ANNS after II.3.104, Stacks 01CB. A skyscraper module over a ringed space, with no separation hypotheses. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

namespace Sky
variable (x : X) (A : Type u) [AddCommGroup A] [Module (X.presheaf.stalk x) A]

/-- Using a proof-indexed product avoids any decidability hypotheses. -/
abbrev values (U : Opens X) := PLift (x ∈ U) → A

def restrict (h : T ≤ U) : values x A U →+ values x A T where
  toFun s ht := s ⟨h ht.down⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def presheaf : X.carrier.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (values x A U.unop)
  map i := AddCommGrpCat.ofHom (restrict x A i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Module (X.presheaf.stalk x) A] in
theorem sheaf : (presheaf x A).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι B z hz
  change ∀ i, values x A (B i) at z
  let f : values x A (iSup B) := fun h ↦ z (Opens.mem_iSup.mp h.down).choose ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩
  have he (i : ι) (hi : PLift (x ∈ B i)) : f ⟨le_iSup B i hi.down⟩ = z i hi := by
    let h : PLift (x ∈ iSup B) := ⟨le_iSup B i hi.down⟩
    let j := (Opens.mem_iSup.mp h.down).choose
    have hj : x ∈ B j := (Opens.mem_iSup.mp h.down).choose_spec
    exact congrArg (fun a : values x A (B j ⊓ B i) ↦ a ⟨⟨hj,hi.down⟩⟩) (hz j i)
  refine ⟨f,fun i ↦ funext (he i),?_⟩
  intro g hg
  change values x A (iSup B) at g
  funext h
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h.down
  exact (congrArg (fun a : values x A (B i) ↦ a ⟨hi⟩) (hg i)).trans (he i ⟨hi⟩).symm

abbrev action (U : Opens X) : Module (R X U) (values x A U) :=
  @Pi.module (PLift (x ∈ U)) (fun _ ↦ A) (R X U) _ (fun _ ↦ inferInstanceAs (AddCommMonoid A)) (fun hu ↦ Module.compHom A (germR hu.down))

local instance (U : (Opens X)ᵒᵖ) :
    Module ((ring X).obj.obj U) ((presheaf x A).obj U) := action x A U.unop

def supported : Modules.Mod X := by
  refine ⟨PresheafOfModules.ofPresheaf (presheaf x A) ?_,sheaf x A⟩
  intro U V f r s
  funext hv
  change germR (f.unop.le hv.down) r • (show values x A U.unop from s) ⟨f.unop.le hv.down⟩ =
    germR hv.down (resR f.unop.le r) • _
  rw [germR_res]
  rfl

end Sky

end ANNS.ChapterII.Ringed.TensorStalk
