module

public import ANNS.ChapterII.FlatExtensionData
public import ANNS.ChapterII.FlatExtensionGauge

/-! # II.3.117. Restriction to the actual subspace of the total space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical

open Bundle

variable {G F : Type} [CommGroup G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [FaithfulSMul G F]
    {Z : Set X} {N : Opens X} (P : Presented (TopCat.of N) G F) (h : Z ⊆ N)

/-- The literal inverse image of the subset on the total space. -/
def region (P : Presented (TopCat.of N) G F) (Z : Set X) : Set P.space.Total :=
  {e | (P.space.projection e).val ∈ Z}

def projection : region P Z → ↥Z := fun e ↦ ⟨(P.space.projection e.val).val,e.property⟩

abbrev chart (i : P.space.Index) := P.space.atlas.trivialization i

def inverseAt (i : P.space.Index) (y : ↥Z × F) (hy : along h y.1 ∈ (chart P i).baseSet) :
    region P Z :=
  ⟨(chart P i).invFun (along h y.1,y.2),by
    change (P.space.projection _).val ∈ Z
    have he : P.space.projection ((chart P i).invFun (along h y.1,y.2)) = along h y.1 :=
      (chart P i).proj_symm_apply' hy
    rw [he]
    exact y.1.property⟩

def inverse (i : P.space.Index) (y : ↥Z × F) : region P Z :=
  if hy : along h y.1 ∈ (chart P i).baseSet then inverseAt P h i y hy
  else inverseAt P h (P.space.atlas.cover (along h y.1)).choose y
    (P.space.atlas.cover _).choose_spec

theorem inverse_val (i : P.space.Index) (y : ↥Z × F)
    (hy : along h y.1 ∈ (chart P i).baseSet) :
    (inverse P h i y).val = (chart P i).invFun (along h y.1,y.2) := by
  unfold inverse
  rw [dite_eq_left hy]
  rfl

theorem inverse_proj (i : P.space.Index) (y : ↥Z × F)
    (hy : along h y.1 ∈ (chart P i).baseSet) :
    projection P (inverse P h i y) = y.1 := by
  apply Subtype.ext
  change (P.space.projection (inverse P h i y).val).val = _
  rw [inverse_val P h i y hy]
  exact congrArg Subtype.val ((chart P i).proj_symm_apply' hy)

theorem intoTarget (i : P.space.Index) :
    Set.MapsTo (Prod.map (along h) (id : F → F))
      (((along h) ⁻¹' (chart P i).baseSet) ×ˢ Set.univ) (chart P i).target := by
  intro y hy
  rw [(chart P i).target_eq]
  exact ⟨hy.1,trivial⟩

def restrictChart (i : P.space.Index) : Trivialization F (projection (Z := Z) P) where
  toFun z := (projection P z, (chart P i z.val).2)
  invFun := inverse P h i
  source := Subtype.val ⁻¹' (chart P i).source
  baseSet := (along h) ⁻¹' (chart P i).baseSet
  target := ((along h) ⁻¹' (chart P i).baseSet) ×ˢ Set.univ
  map_source' z hz := ⟨(chart P i).mem_source.mp hz,trivial⟩
  map_target' y hy := by
    change (inverse P h i y).val ∈ (chart P i).source
    rw [inverse_val P h i y hy.1]
    exact (chart P i).map_target' (intoTarget P h i hy)
  left_inv' z hz := by
    apply Subtype.ext
    rw [inverse_val P h i (projection P z,(chart P i z.val).2) ((chart P i).mem_source.mp hz)]
    change (chart P i).invFun (P.space.projection z.val,(chart P i z.val).2) = z.val
    rw [← (chart P i).proj_toFun z.val hz]
    exact (chart P i).left_inv' hz
  right_inv' y hy := by
    apply Prod.ext
    · exact inverse_proj P h i y hy.1
    · change (chart P i (inverse P h i y).val).2 = _
      rw [inverse_val P h i y hy.1]
      exact congrArg Prod.snd ((chart P i).right_inv' (intoTarget P h i hy))
  open_source := (chart P i).open_source.preimage continuous_subtypeVal
  open_baseSet := (chart P i).open_baseSet.preimage (along h).continuous
  open_target := ((chart P i).open_baseSet.preimage (along h).continuous).prod isOpen_univ
  continuousOn_toFun :=
    (((continuous_subtypeVal.comp P.space.continuous).comp continuous_subtypeVal).subtype_mk
      (fun z : region P Z ↦ z.property)).continuousOn.prodMk
        ((chart P i).continuousOn_toFun.comp continuous_subtypeVal.continuousOn
          (fun _ ↦ id)).snd
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr <|
    ((chart P i).continuousOn_invFun.comp ((along h).continuous.prodMap continuous_id).continuousOn
      (intoTarget P h i)).congr
      (fun y hy ↦ inverse_val P h i y hy.1)
  source_eq := Set.ext fun _ ↦ (chart P i).mem_source
  target_eq := rfl
  proj_toFun _ _ := rfl

def restrictAtlas : Atlas P.space.Index (TopCat.of Z) (region P Z) G F (projection P) where
  trivialization := restrictChart P h
  cover z := P.space.atlas.cover (along h z)
  transition i j x := P.space.atlas.transition i j (along h x)
  continuousOn_transition i j :=
    (P.space.atlas.cocycle.pullback (along h)).continuousOn_transition i j
  transition_formula := by
    intro i j z hi hj v
    apply Prod.ext
    · exact inverse_proj P h j (z,v) hj
    · change (chart P i (inverse P h j (z,v)).val).2 = _
      rw [inverse_val P h j (z,v) hj]
      exact congrArg Prod.snd (P.space.atlas.transition_formula i j (along h z) hi hj v)

def restrict : Presented (TopCat.of Z) G F where
  space := {
    Index := P.space.Index
    Total := region P Z
    projection := projection P
    atlas := restrictAtlas P h }
  flat := P.space.atlas.cocycle.pullback_isFlat (along h) P.flat

theorem restrict_class :
    classOfBundle (restrict P h) = restrictClass P.space.atlas.cocycle P.flat h := rfl

end Extension
end FlatClass
end ANNS.ChapterII.Transition
