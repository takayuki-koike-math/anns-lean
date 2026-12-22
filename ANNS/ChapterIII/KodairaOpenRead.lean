module

public import ANNS.ChapterIII.KodairaOpenPower

/-! # ANNS III.2.136. Holomorphic sections and frames commute with passage to open subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

namespace AlongOpen

variable (a : AlongOpen L M)


theorem reads (e : L.data.Frame T) (f : M.data.Frame D)
    (h : y.val ∈ T) (k : y ∈ D)
    (he : ∀ i,a.iso y (f.basis ⟨y,k⟩ i) = e.basis ⟨y.val,h⟩ i) (w : M.V y) :
    f.read y w = e.read y.val (a.iso y w) := by
  have eq : f.read y = (e.read y.val).comp (a.iso y).toLinearMap := by
    apply (f.basis ⟨y,k⟩).ext
    intro i
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,he,← f.column k,← e.column h,
      e.read_write h,f.read_write k]
  exact DFunLike.congr_fun eq w

theorem regular (s : ∀ z, L.V z) (t : ∀ w, M.V w)
    (h : ∀ᶠ z in 𝓝 y,a.iso z (t z) = s z.val) :
    M.data.Good t y ↔ L.data.Good s y.val := by
  obtain ⟨T,D,e,f,ht,hd,he⟩ := a.charts y
  have hh : (fun z => f.read z (t z)) =ᶠ[𝓝 y]
      (fun z : U => e.read z.val (s z.val)) := by
    filter_upwards [h,D.isOpen.eventually_mem hd,
      continuous_subtypeVal.continuousAt.eventually (T.isOpen.eventually_mem ht)] with z hz h₁ h₂
    rw [a.reads e f h₂ h₁ (he z h₂ h₁),hz]
  rw [f.good_iff hd,e.good_iff ht]
  constructor
  · intro hv
    have h' := hv.congr hh
    exact good_pi.mpr fun i => Lift.reflects A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      y (fun z => e.read z (s z) i) (good_pi.mp h' i)
  intro hv
  exact (hv.comp (Lift.projection A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph y)).congr hh.symm

def window (U T : Opens X) : Opens U :=
  ⟨Subtype.val ⁻¹' (T : Set X),T.isOpen.preimage continuous_subtypeVal⟩

def frame (e : L.data.Frame T) : M.data.Frame (window U T) where
  basis z := (e.basis ⟨z.val.val,z.property⟩).map (a.iso z.val).symm
  sections i := by
    apply (M.data.section_criterion _ (fun z => (a.iso z).symm (e.write z.val (Pi.single i 1))) ?_).mpr
    · intro z hz
      exact (a.regular _ _ (Eventually.of_forall fun _ => LinearEquiv.apply_symm_apply _ _)).mpr
        (e.column_good hz i)
    intro z
    rw [e.column (show z.val.val ∈ T from z.property)]
    rfl

theorem frame_read (e : L.data.Frame T) (h : y.val ∈ T) (v : M.V y) :
    (a.frame e).read y v = e.read y.val (a.iso y v) :=
  a.reads e (a.frame e) h h (fun _ => LinearEquiv.apply_symm_apply _ _) v

end AlongOpen

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
