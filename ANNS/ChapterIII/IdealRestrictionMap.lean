module

public import ANNS.ChapterIII.ComplexSecondCoherence

/-! # ANNS III.2.164. From the ambient vanishing ideal to the full ideal on a closed subspace -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace IdealComparison

variable (J : DefiningIdeal R) (Z : Set J.base)

abbrev above := vanishing R (J.j '' Z)
abbrev below := vanishing J.object Z

theorem subset (s : Sections R.space U) (h : s ∈ J.onOpen U) :
    s ∈ (above J Z).onOpen U := by
  apply (vanishing_iff _).mpr
  rintro ⟨_,hv⟩ ⟨p,_,rfl⟩
  exact J.mem_support_iff.mp p.property U hv s h

theorem restrict_mem (s : Sections R.space U) :
    J.restriction U s ∈ (below J Z).onOpen (J.pre U) ↔ s ∈ (above J Z).onOpen U := by
  rw [below,above,vanishing_iff,vanishing_iff]
  constructor
  · intro h
    rintro ⟨_,hv⟩ ⟨p,hp,rfl⟩
    exact (J.value_restrict (U := U) ⟨p,hv⟩ s).symm.trans (h _ hp)
  intro h p hp
  exact (J.value_restrict p s).trans (h _ ⟨p.val,hp,rfl⟩)

def embedding : J.asModule ⟶ (above J Z).asModule := ⟨{
  app V := ModuleCat.ofHom {
    toFun := fun s ↦ ⟨s.val,subset J Z (U := V.unop) s.val s.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  naturality := by
    intro V W j
    ext s
    rfl }⟩

abbrev imageModule : SheafOfModules.{0} (structureSheaf R) :=
  (Modules.direct J.ambient).obj (below J Z).asModule

def project : (above J Z).asModule ⟶ imageModule J Z := ⟨{
  app V := ConcreteCategory.ofHom {
    toFun := fun s ↦ ⟨J.restriction V.unop s.val,(restrict_mem J Z _).mpr s.property⟩
    map_add' s t := Subtype.ext (map_add (J.restriction V.unop) s.val t.val)
    map_smul' a s := Subtype.ext (map_mul (J.restriction V.unop) a s.val) }
  naturality := by
    intro V W j
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (Subtype.ext (funext fun p ↦ J.proj_res j.unop p.val p.property s.val)) }⟩

end IdealComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
