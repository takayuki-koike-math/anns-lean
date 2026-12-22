module

public import ANNS.ChapterIII.StrictFiberPair

/-! # ANNS III.2.71–72. The open part of a product parametrized by a block -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {m r n : ℕ} {Ω : Opens (H m)} {Δ : Opens (H r)} {U : Opens (H (m+r))}

variable (b : Block Ω Δ U)

variable (i : model Ω ⟶ R) (j : model Δ ⟶ T)
    [hi : LocallyRingedSpace.IsOpenImmersion i.val] [hj : LocallyRingedSpace.IsOpenImmersion j.val]

def region (i : model Ω ⟶ R) (j : model Δ ⟶ T) (U : Opens (H (m+r))) :
    Set P.obj.space :=
  {p | ∃ (u : Ω) (v : Δ), i.val.base u = P.left.val.base p ∧
    j.val.base v = P.right.val.base p ∧ concat u v ∈ U}

theorem region_open : IsOpen (region P i j U) := by
  let V : Set (Ω × Δ) := {p | concat p.1 p.2 ∈ U}
  have hv : IsOpen V := U.isOpen.preimage ((Slice.blocks m r).symm.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)))
  let F : Ω × Δ → R.space × T.space := fun p => (i.val.base p.1,j.val.base p.2)
  have hf : IsOpenMap F := hi.base_open.isOpenMap.prodMap hj.base_open.isOpenMap
  have he : region P i j U = P.coordinates ⁻¹' (F '' V) := by
    ext p
    constructor
    · rintro ⟨u,v,hu,hv,h⟩
      exact ⟨(u,v),h,Prod.ext hu hv⟩
    rintro ⟨⟨u,v⟩,h,hp⟩
    exact ⟨u,v,congrArg Prod.fst hp,congrArg Prod.snd hp,h⟩
  rw [he]
  exact (hf V hv).preimage P.embedding.continuous


omit hi hj

def Data.enter : model U ⟶ P.obj :=
  P.pair (example_2_31_i (example_2_3_domain U)) (b.fst ≫ i) (b.snd ≫ j)

theorem Data.enter_left : P.enter b i j ≫ P.left = b.fst ≫ i :=
  P.pair_left _ _ _

theorem Data.enter_right : P.enter b i j ≫ P.right = b.snd ≫ j :=
  P.pair_right _ _ _

theorem Data.enter_coords (z : U) :
    P.coordinates ((P.enter b i j).val.base z) =
      (i.val.base (b.fst.val.base z),j.val.base (b.snd.val.base z)) :=
  P.coords _ _ _ _

theorem Data.inside (z : U) : (P.enter b i j).val.base z ∈ region P i j U := by
  have e := P.enter_coords b i j z
  refine ⟨b.fst.val.base z,b.snd.val.base z,congrArg Prod.fst e.symm,
    congrArg Prod.snd e.symm,?_⟩
  rw [b.concat_base]
  exact z.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
