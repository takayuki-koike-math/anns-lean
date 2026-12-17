module

public import ANNS.ChapterIII.SubmanifoldRestriction
public import Oka.SteinSubspaceSheaf

/-! # ANNS III.2.8(ii). Comparison with Oka's induced sheaf of reduced functions -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

variable {U V : Opens X} {x : X}

open Oka.Stein

theorem induced_ring (D : Opens S) : Induced.algebra A.oka S D = h.atlas.Ring D := by
  apply Subring.ext
  intro f
  constructor
  · intro hf
    let t : Induced.algebra A.oka S D := ⟨f,hf⟩
    intro v
    obtain ⟨W,i,hw,U,k,b,hb⟩ := Induced.rep (A := A.oka) (Y := D) t v.val v.property
    let s : A.Ring U := b
    refine ⟨W,hw,homOfLE i,extend s ∘ Subtype.val,fun x ↦ ?_⟩
    exact ⟨(extend_good s (k x)).comp (h.inclusion x.val),
      (extend_eq s ⟨x.val.val,k x⟩).trans (hb x)⟩
  · intro hf
    let s : h.atlas.Ring D := ⟨f,hf⟩
    intro v
    obtain ⟨g,hg,he⟩ := h.extension_iff.mp (extend_good s v.property)
    obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hg.near
    let U : Opens X := ⟨V,ho⟩
    have hp : v.val ∈ pre S U := hv
    obtain ⟨L,hl,hlo,hvl⟩ := mem_nhds_iff.mp ((D.isOpen.eventually_mem v.property).and
      (((pre S U).isOpen.eventually_mem hp).and he))
    let W : Opens S := ⟨L,hlo⟩
    let i : W ≤ D := fun _ hx ↦ (hl hx).1
    refine ⟨W,hvl,homOfLE i,U,fun x ↦ (hl x.property).2.1,A.ofGood U g (fun _ hx ↦ hV hx),?_⟩
    intro x
    exact (hl x.property).2.2.trans (extend_eq s ⟨x.val,i x.property⟩)

def fromInduced (D : Opens S) : Induced.algebra A.oka S D →+* h.atlas.Ring D where
  toFun t := ⟨t.val,by rw [← h.induced_ring]; exact t.property⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def inducedMap : (A.oka.induced S).R ⟶ h.atlas.scalarSheaf :=
  ⟨{app := fun D ↦ RingCat.ofHom (h.fromInduced D.unop)
    naturality := fun _ _ _ ↦ rfl}⟩

def inducedIso : (A.oka.induced S).R ≅ h.atlas.scalarSheaf := by
  have hc (D) : IsIso (h.inducedMap.hom.app D) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨fun _ _ he ↦ Subtype.ext (congrArg (fun x : h.atlas.Ring D.unop ↦ x.val) he),fun t ↦ ?_⟩
    let s : h.atlas.Ring D.unop := t
    have hs : s.val ∈ Induced.algebra A.oka S D.unop := by rw [h.induced_ring]; exact s.property
    exact ⟨⟨s.val,hs⟩,rfl⟩
  have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map h.inducedMap) :=
    NatIso.isIso_of_isIso_app h.inducedMap.hom
  have : IsIso h.inducedMap := isIso_of_reflects_iso _ (CategoryTheory.sheafToPresheaf _ _)
  exact asIso h.inducedMap

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
