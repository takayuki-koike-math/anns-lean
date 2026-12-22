module

public import ANNS.ChapterIII.KodairaRestriction
public import ANNS.ChapterIII.NadelIdealTensor
public import ANNS.ChapterIII.IdealMembership

/-! # ANNS III.2.136. Interpolation of prescribed classes on disjoint parts of the support -/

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
open Modules HolBundle DefiningIdeal
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


attribute [local instance] ANNS.ChapterII.sections_additive


variable {B : LocRingSpC} (J : DefiningIdeal B) (L : Modules.Mod B.space.toRingedSpace)
    {ι : Type}


abbrev H1Zero (M : Modules.Mod S) : Prop :=
  IsZero ((sheafCohomology S.carrier (ring S) ⊤ 1).obj M)

theorem off_support_zero {U : Opens B.space} (hv : ∀ x ∈ U,x ∉ J.support)
    (v : sec L U) : (cokernel.π (J.multiply L)).val.app (op U) v = 0 := by
  have he : (1 : R B.space.toRingedSpace U) ∈ J.onOpen U := by
    apply (J.onOpen_iff _).mpr
    intro x
    rw [J.off_support (hv x.val x.property)]
    trivial
  let f : sec J.asModule U := ⟨(1 : R B.space.toRingedSpace U),he⟩
  have h := quotient_zero (J.multiply L) (pureTensor f v)
  rw [J.multiply_pure,show J.sectionScalar f = 1 from rfl,one_smul] at h
  exact h

theorem patch_sections (V : ι → Opens B.space) (hv : ⊤ ≤ iSup V)
    (hi : ∀ i j,i ≠ j → ∀ x ∈ (V i ⊓ V j : Opens B.space),x ∉ J.support)
    (w : ∀ i,sec L (V i)) (hf : Modules.Flat L) (h₁ : H1Zero (J.tensorWith L)) :
    ∃ t : sec L ⊤, ∀ i,∃ u : sec (J.tensorWith L) (V i),
      (J.multiply L).val.app (op (V i)) u = resM le_top t - w i := by
  let f := J.multiply L
  let π := cokernel.π f
  let s : ∀ i, sec (cokernel f) (V i) := fun i => π.val.app (op (V i)) (w i)
  have hm : TopCat.Presheaf.IsCompatible (cokernel f).val.presheaf V s := by
    intro i j
    by_cases e : i = j
    · subst j
      rfl
    change resM inf_le_left (π.val.app (op (V i)) (w i)) =
      resM inf_le_right (π.val.app (op (V j)) (w j))
    rw [← map_res,← map_res]
    exact (off_support_zero J L (hi i j e) _).trans (off_support_zero J L (hi i j e) _).symm
  obtain ⟨v,he⟩ := (TopCat.Sheaf.existsUnique_gluing'
    ((SheafOfModules.toSheaf.{0} _).obj (cokernel f)) V ⊤ (fun _ => homOfLE le_top) hv _ hm).exists
  obtain ⟨t,rfl⟩ := onto_quotient f (J.multiply_mono L hf) h₁ v
  refine ⟨t,fun i => quotient_ker f (J.multiply_mono L hf) _ ?_⟩
  rw [map_sub,map_res]
  exact sub_eq_zero.mpr (he i)

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
