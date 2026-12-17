module

public import ANNS.ChapterIII.RealAssembly

/-! # ANNS III.2.22. Unique gluing of the real de Rham complex in arbitrary degree -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace RealFamily

variable {P} {ι : Type} (Q : ι → Opens X) (s : ∀ i, P.RealForms (Q i) k)

def Agrees : Prop := ∀ i j, P.realRes k (inf_le_left (b := Q j)) (s i) =
    P.realRes k (inf_le_right (a := Q i)) (s j)

def paste : P.RealValues := fun a x ↦
  if h : x ∈ iSup Q then realAt (s (Opens.mem_iSup.mp h).choose) a x else 0

variable (hs : Agrees Q s)

include hs in
theorem paste_eq (a : P.Display) (hx : x ∈ a.base) (j : ι) (hj : x ∈ Q j) :
    paste Q s a x = realAt (s j) a x := by
  have h : x ∈ iSup Q := Opens.mem_iSup.mpr ⟨j,hj⟩
  let i := (Opens.mem_iSup.mp h).choose
  have ht : x ∈ Q i ⊓ Q j := ⟨(Opens.mem_iSup.mp h).choose_spec,hj⟩
  rw [paste,dite_eq_left h,← realAt_smaller (s i) a inf_le_left hx ht,hs i j,
    realAt_smaller (s j) a inf_le_right hx ht]

include hs in
theorem paste_smooth : P.IsRealField (iSup Q) k (paste Q s) where
  pure a x hx hu := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    rw [paste_eq Q s hs a hx j hj]
    exact realAt_pure _ a hx hj
  bar a x hx hu := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    rw [paste_eq Q s hs a hx j hj]
    exact realAt_bar _ a x
  coords a b e x ha hu := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    rw [paste_eq Q s hs a ha j hj,paste_eq Q s hs b (e ha) j hj]
    exact realAt_coords _ _ _ e ha hj
  smooth a z hz hu := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    have ht : z ∈ (a.cut (Q j)).domain := ⟨hz.1,a.from_domain hz,hj⟩
    refine ⟨(a.cut (Q j)).domain,(s j).val ⟨a.cut (Q j),a.cut_in _⟩,ht,?_⟩
    filter_upwards [(a.cut (Q j)).domain.isOpen.eventually_mem ht] with y hy
    have he := (a.cut _).from_domain hy
    exact (paste_eq Q s hs a he.1 j he.2).trans (realAt_coord_eq (s j) a hy)

include hs in
theorem glue : ∃! v : P.RealForms (iSup Q) k,
    ∀ j, P.realRes k (le_iSup Q j) v = s j := by
  obtain ⟨v,hv,hu⟩ := (paste_smooth Q s hs).assemble
  refine ⟨v,fun j ↦ real_ext ?_,fun w hw ↦ hu w ?_⟩
  · intro a x hx hj
    rw [realAt_smaller _ _ _ hx hj,hv a _ hx (le_iSup Q j hj),paste_eq Q s hs a hx j hj]
  · intro a x hx ht
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp ht
    rw [← realAt_smaller w a (le_iSup Q j) hx hj,hw j,paste_eq Q s hs a hx j hj]

end RealFamily

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
