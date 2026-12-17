module

public import ANNS.ChapterIII.FormAssembly

/-! # ANNS III.2.17. Gluing columns of smooth forms for any open cover, including the empty cover. -/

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

namespace Form

variable {P} {ι : Type} (Q : ι → Opens X) (s : ∀ i, P.Form (Q i) p q)

def Agrees : Prop := ∀ i j, P.restrictForm p q (inf_le_left (b := Q j)) (s i) =
    P.restrictForm p q (inf_le_right (a := Q i)) (s j)

def paste : P.Values := fun a x i ↦
  if h : x ∈ iSup Q then point (s (Opens.mem_iSup.mp h).choose) a x i else 0

variable (hs : Agrees Q s)

include hs in
theorem paste_eq (a : P.Display) (hx : x ∈ a.base) (j : ι) (hj : x ∈ Q j) (i : Fin r) :
    paste Q s a x i = point (s j) a x i := by
  have h : x ∈ iSup Q := Opens.mem_iSup.mpr ⟨j,hj⟩
  let k := (Opens.mem_iSup.mp h).choose
  have ht : x ∈ Q k ⊓ Q j := ⟨(Opens.mem_iSup.mp h).choose_spec,hj⟩
  rw [paste,dite_eq_left h,← point_restrict (s k) a inf_le_left hx ht i,hs k j,
    point_restrict (s j) a inf_le_right hx ht]

include hs in
theorem paste_smooth : P.SmoothValues (iSup Q) p q (paste Q s) where
  degree a x hx hu i := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    rw [paste_eq Q s hs a hx j hj i]
    exact point_degree _ a hx hj i
  transform a b x ha hb hu i := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    rw [paste_eq Q s hs a ha j hj i,point_change (s j) a b ha hb hj i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [paste_eq Q s hs b hb j hj k]
  smooth a i z hz hu := by
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hu
    have ht : z ∈ (a.cut (Q j)).domain := ⟨hz.1,a.from_domain hz,hj⟩
    refine ⟨(a.cut (Q j)).domain,(s j).val ⟨a.cut (Q j),a.cut_in _⟩ i,ht,?_⟩
    filter_upwards [(a.cut (Q j)).domain.isOpen.eventually_mem ht] with y hy
    have he := (a.cut _).from_domain hy
    exact (paste_eq Q s hs a he.1 j he.2 i).trans (point_column (s j) a i hy)

include hs in
theorem glue : ∃! v : P.Form (iSup Q) p q,
    ∀ j, P.restrictForm p q (le_iSup Q j) v = s j := by
  obtain ⟨v,hv,hu⟩ := (paste_smooth Q s hs).assemble
  refine ⟨v,fun j ↦ point_ext ?_,fun w hw ↦ hu w ?_⟩
  · intro a x hx hj i
    rw [point_restrict _ _ _ hx hj,hv a _ hx (le_iSup Q j hj),paste_eq Q s hs a hx j hj]
  · intro a x hx ht i
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp ht
    rw [← point_restrict w a (le_iSup Q j) hx hj,hw j,paste_eq Q s hs a hx j hj]

end Form

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
