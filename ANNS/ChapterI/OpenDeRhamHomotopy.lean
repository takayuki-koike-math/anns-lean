module

public import ANNS.ChapterI.OpenDeRhamPullback
public import ANNS.ChapterI.PoincareStarDomain

/-! # I.8.42: an actual smooth homotopy induces equal de Rham maps

The homotopy is a smooth map on an open neighborhood of [0,1] times the
source. The cochain primitive is the integrated contraction of its actual
pullback. Equality is proved on the actual de Rham quotient, in all positive
degrees, for complete complex normed coefficient spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {U : Opens E} {W : Opens V} {p : ℕ}

structure OpenHomotopy (U : Opens E) (W : Opens V) where
  domain : Opens (ℝ × E)
  map : ℝ × E → V
  smooth : ContDiffOn ℝ ∞ map domain
  mapsTo : MapsTo map domain W
  cylinder : (uIcc (0 : ℝ) 1) ×ˢ (U : Set E) ⊆ domain

namespace OpenHomotopy

variable (H : OpenHomotopy U W)

theorem sliceSmooth (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun x ↦ H.map (t,x)) U :=
  H.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ H.cylinder ⟨ht,hx⟩)

theorem sliceMapsTo (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    MapsTo (fun x ↦ H.map (t,x)) U W := fun _ hx ↦ H.mapsTo (H.cylinder ⟨ht,hx⟩)

def atTime (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    Space (F := F) W p →ₗ[ℂ] Space (F := F) U p :=
  pullback U W (fun x ↦ H.map (t,x)) (H.sliceSmooth t ht) (H.sliceMapsTo t ht)

def primitive (η : Space (F := F) W (p+1)) : Space (F := F) U p :=
  pack U (FormHomotopy.homotopyOperator H.map (η : V → _) 0 1)
    (FormHomotopy.homotopyOperator_smooth H.domain.isOpen U.isOpen H.smooth (OpenEuclideanForms.smooth W η)
      H.mapsTo H.cylinder)

theorem primitive_apply (η : Space (F := F) W (p+1)) {x : E} (hx : x ∈ U) :
    H.primitive η x=FormHomotopy.homotopyOperator H.map (η : V → _) 0 1 x :=
  pack_apply_mem U _ (FormHomotopy.homotopyOperator_smooth H.domain.isOpen U.isOpen
    H.smooth (OpenEuclideanForms.smooth W η) H.mapsTo H.cylinder) hx

variable [CompleteSpace F]

theorem d_primitive (η : Space (F := F) W (p+1)) (hc : d W η=0) :
    d U (H.primitive η)=H.atTime 1 right_mem_uIcc η-H.atTime 0 left_mem_uIcc η := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx,sub_apply]
  have he : (H.primitive η : E → _)=ᶠ[𝓝 x]
      FormHomotopy.homotopyOperator H.map (η : V → _) 0 1 :=
    Filter.mem_of_superset (U.isOpen.mem_nhds hx) (fun _ hy ↦ H.primitive_apply η hy)
  rw [he.extDeriv_eq]
  change _=pullback U W _ _ _ η x-pullback U W _ _ _ η x
  rw [pullback_apply U W _ _ _ η hx,pullback_apply U W _ _ _ η hx]
  exact FormHomotopy.homotopy_closed_primitive H.domain.isOpen U.isOpen W.isOpen H.smooth
    (OpenEuclideanForms.smooth W η) H.mapsTo H.cylinder (closed_on W hc) hx

local instance : AddCommGroup (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.module
local instance : AddCommGroup (d (F := F) (p := p) W).ker := (d (F := F) (p := p) W).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) W).ker := (d (F := F) (p := p) W).ker.module

theorem cohomologyPullback_eq :
    cohomologyPullback (F := F) (p := p) U W (fun x ↦ H.map (1,x))
      (H.sliceSmooth 1 right_mem_uIcc) (H.sliceMapsTo 1 right_mem_uIcc)=
    cohomologyPullback U W (fun x ↦ H.map (0,x))
      (H.sliceSmooth 0 left_mem_uIcc) (H.sliceMapsTo 0 left_mem_uIcc) := by
  apply LinearMap.ext
  intro q
  obtain ⟨η,rfl⟩ := (boundary (F := F) (p := p) W).range.mkQ_surjective q
  change (Submodule.Quotient.mk (pullbackCycles U W (fun x ↦ H.map (1,x))
    (H.sliceSmooth 1 right_mem_uIcc) (H.sliceMapsTo 1 right_mem_uIcc) η) :
      PositiveCohomology (F := F) U p)=
    Submodule.Quotient.mk (pullbackCycles U W (fun x ↦ H.map (0,x))
      (H.sliceSmooth 0 left_mem_uIcc) (H.sliceMapsTo 0 left_mem_uIcc) η)
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨H.primitive η.val,?_⟩
  apply Subtype.ext
  exact H.d_primitive η.val η.property

end OpenHomotopy
end ANNS.OpenEuclideanForms
