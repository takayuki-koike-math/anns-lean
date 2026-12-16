module

public import ANNS.ChapterII.HomGermColumns

/-! # ANNS II.3.103 and II.3.108. A family that is a basis at one stalk gives a frame near that point for a finite locally free sheaf. -/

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

theorem frame_near (hm : FiniteLocallyFree M) (v : I → sec M U) (hx : x ∈ U)
    (b : Module.Basis I (X.presheaf.stalk x) (stalk M x)) (he : ∀ i, b i = germ M hx (v i)) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ ∃ p : FrameGerms.Data M D I,
      ∀ i, p.v i = resM k (v i) := by
  obtain ⟨D,k,hd,ha⟩ := bijective_near (finite X I) hm (columns v) hx (columns_bijective v hx b he)
  refine ⟨D,k,hd,⟨fun i ↦ resM k (v i),fun y hy ↦
    ((standard U I).atPoint y (k hy)).map
      (LinearEquiv.ofBijective (value (columns v) (k hy)) (ha y hy)),?_⟩,fun _ ↦ rfl⟩
  intro y hy i
  rw [Module.Basis.map_apply,germ_res]
  exact columns_value v (k hy) i

theorem realize_basis (hm : FiniteLocallyFree M) (hx : x ∈ U)
    (b : Module.Basis I (X.presheaf.stalk x) (stalk M x)) :
    ∃ D ≤ U, ∃ (_ : x ∈ D) (p : FrameGerms.Data M D I),
      ∀ (hd : x ∈ D), p.atPoint x hd = b := by
  obtain ⟨V,k,hv,v,hv'⟩ := StalkHom.common_reps hx (fun i ↦ b i)
  obtain ⟨D,l,hd,p,hp⟩ := frame_near hm v hv b (fun i ↦ (hv' i).symm)
  refine ⟨D,l.trans k,hd,p,fun h ↦ DFunLike.ext _ _ (fun i ↦ ?_)⟩
  rw [p.agree,hp,germ_res,hv']

end ANNS.ChapterII.Ringed.HomGerm
