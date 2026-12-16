module

public import ANNS.ChapterII.StalkHomFiniteFamily
public import ANNS.ChapterII.StalkHomAction

/-! # ANNS II.3.103–104. The germs of a local frame determine maps on the stalk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}
 {x : X}
open Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf dual scalars sections atOpen eval)
attribute [local instance] InternalHom.sectionModule

variable {I : Type u} [Fintype I] (e : InternalHom.Chart M U I) (hu : x ∈ U)
    (N : Modules.Mod X)

def vector (i : I) : stalk M x := germ M hu (e.basis le_rfl i)

omit [Fintype I] in
theorem vector_restrict (k : V ≤ U) (hv : x ∈ V) (i : I) :
    vector e hu i = germ M hv (e.basis k i) := by
  rw [vector,← germ_res k _ hv,e.basis_res]

theorem expansion (k : V ≤ U) (hv : x ∈ V) (s : sec M V) :
    ∑ i, germR hv (e.coord k s i) • vector e hu i = germ M hv s := by
  have h := congrArg (germ M hv) (e.expansion k s)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [germ_smul,vector_restrict e hu k hv]

include hu in
theorem generated (v : stalk M x) :
    ∃ a : I → X.presheaf.stalk x, ∑ i, a i • vector e hu i = v := by
  obtain ⟨V,k,hv,s,rfl⟩ := rep hu v
  exact ⟨_,expansion e hu k hv s⟩

theorem map_ext {L K : stalk M x →ₗ[X.presheaf.stalk x] stalk N x}
    (h : ∀ i, L (vector e hu i) = K (vector e hu i)) : L = K := by
  ext v
  obtain ⟨a,rfl⟩ := generated e hu v
  simp only [map_sum,map_smul,h]

theorem action_basis (k : V ≤ U) (hv : x ∈ V) (f : sec (homSheaf M N) V) (i : I) :
    action M N x (germ _ hv f) (vector e hu i) = germ N hv (e.read k N f i) := by
  rw [vector_restrict e hu k hv,action_germ,e.read_apply]

include e hu in
theorem surj : Function.Surjective (action M N x) := by
  intro q
  obtain ⟨V,k,hv,a,ha⟩ := common_reps hu (fun i ↦ q (vector e hu i))
  refine ⟨germ _ hv ((e.read k N).symm a), map_ext e hu N ?_⟩
  intro i
  rw [action_basis e hu N k hv,LinearEquiv.apply_symm_apply,ha]

end ANNS.ChapterII.Ringed.StalkHom
