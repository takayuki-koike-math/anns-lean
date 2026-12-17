module

public import ANNS.ChapterIII.ComplexManifold

/-! # ANNS III.2.1. Descent of functions on a locally ringed space covered by function models -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

open LocallyRingedSpace.IsOpenImmersion

def SeparatedByValues (R : LocRingSpC) : Prop :=
  ∀ {U : Opens R.space} {s t : Sections R.space U},
    (∀ z : U, R.value z s = R.value z t) → s = t

theorem separated_functions {Z : TopCat.{0}} (P : Functions Z) :
    SeparatedByValues P.object :=
  fun {_ _ _} h ↦ Subtype.ext (funext fun z ↦
    (P.value_point z _).symm.trans ((h z).trans (P.value_point z _)))

variable {ι : Type} (L : ι → LocRingSpC) (j : ∀ i, L i ⟶ R)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (j i).val]

def patchCover (U : Opens R.space) (i : ι) : Opens R.space :=
  imageOpen (j i) ((Opens.map (j i).val.base).obj U)

theorem patchCover_le (U : Opens R.space) (i : ι) : patchCover L j U i ≤ U :=
  image_preimage_subset _ _

variable (hc : ∀ z : R.space, ∃ i, z ∈ range (j i).val.base)

include hc in
theorem patchCover_all (U : Opens R.space) : U ≤ iSup (patchCover L j U) := by
  intro z hz
  obtain ⟨i,v,rfl⟩ := hc z
  exact Opens.mem_iSup.mpr ⟨i,v,hz,rfl⟩

include hc in
theorem separated_of_cover (hl : ∀ i, SeparatedByValues (L i)) : SeparatedByValues R := by
  intro U s t h
  apply R.space.sheaf.eq_of_locally_eq' (patchCover L j U) U
    (fun i ↦ homOfLE (patchCover_le L j U i)) (patchCover_all L j hc U)
  intro i
  let T := (Opens.map (j i).val.base).obj U
  have he : (j i).val.c.app (op U) s = (j i).val.c.app (op U) t :=
    hl i fun v ↦ (remark_3_95 (j i) (V := U) v s).trans
      ((h _).trans (remark_3_95 (j i) (V := U) v t).symm)
  exact (ConcreteCategory.congr_hom (app_invApp (j i).val U) s).symm.trans
    ((congrArg (invApp (j i).val T) he).trans
      (ConcreteCategory.congr_hom (app_invApp (j i).val U) t))

theorem SeparatedByValues.glue (hs : SeparatedByValues R) {U : Opens R.space}
    {V : ι → Opens R.space} (hv : ∀ i, V i ≤ U) (ht : U ≤ iSup V)
    {g : R.space → ℂ} (h : ∀ i, Represents (X := R) (V i) g) :
    Represents (X := R) U g := by
  choose s he using h
  have hh : TopCat.Presheaf.IsCompatible R.space.presheaf V s := by
    intro i k
    apply hs
    intro z
    exact (value_res inf_le_left (s i) z).trans ((he i _).trans
      ((he k _).symm.trans (value_res inf_le_right (s k) z).symm))
  obtain ⟨t,hd,_⟩ := R.space.sheaf.existsUnique_gluing' V U
    (fun i ↦ homOfLE (hv i)) ht s hh
  refine ⟨t,fun z ↦ ?_⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (ht z.property)
  let w : V i := ⟨z,hi⟩
  exact (value_res (hv i) t w).symm.trans
    ((congrArg (R.value w) (hd i)).trans (he i w))

end ANNS.ChapterIII.ComplexGeometry
