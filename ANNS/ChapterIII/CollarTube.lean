module

public import ANNS.ChapterIII.CollarParameter

/-! # ANNS III.2.158. The smooth product neighbourhood and formula (207) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a : Coordinate A}
variable {f g : X × ℝ → X × ℝ} {z : X × ℝ}
variable {S : Set (X × ℝ)} {e h : OpenPartialHomeomorph (X × ℝ) (X × ℝ)}
variable {P : X × ℝ → X}
variable {D : Opens X} {r : ℝ}

open Plurisubharmonic.Space

def validSet (A : Functions X) (v : X → ℝ) (U : Opens X) :=
  {y | (y ∈ frontier (U : Set X) ↔ v y = 0) ∧ (y ∈ U ↔ v y < 0) ∧
    Regular A v y ∧ CkStrictAt A 2 v y}

theorem valid_near (g : StrictDefiner A v U) :
    frontier (U : Set X) ⊆ interior (validSet A v U) := by
  intro x hx
  obtain ⟨_,s,c⟩ := g.defines x hx
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [g.smooth.regular_open.eventually_mem (g.regular x hx),
    Extends.near s,c.eventually_nhds] with y hy j e
  exact ⟨⟨fun m => (g.defines _ m).1,fun m => frontier_regular hy m e⟩,
    e.self_of_nhds,hy,j⟩

/-- A product tube as in (207). Smoothness is expressed in the ambient
    product. Its two maps are restrictions of mutually inverse maps
    smooth in neighbourhoods in X × ℝ, including at all points of time zero. -/
structure Tube (A : Functions X) (v : X → ℝ) (U W : Opens X) where
  L : Opens X
  mem : frontier (U : Set X) ⊆ L
  compact : IsCompact (closure (L : Set X))
  inside : closure (L : Set X) ⊆ W
  valid : (L : Set X) ⊆ validSet A v U
  width : ℝ
  pos : 0 < width
  param : (↥(frontier (U : Set X)) × ↥(Ioo (-width) width)) ≃ₜ ↥L
  zero : ∀ x, (param (x,⟨0,neg_lt_zero.mpr pos,pos⟩)).val = x.val
  height : ∀ x t, v (param (x,t)).val = t.val
  ambient : OpenPartialHomeomorph (X × ℝ) (X × ℝ)
  realizes : ∀ (x : frontier (U : Set X)) (t : Ioo (-width) width), (x.val,t.val) ∈ ambient.source ∧
    ambient (x.val,t.val) = ((param (x,t)).val,0) ∧
    InFrame A ambient (x.val,t.val) ∧ InFrame A ambient.symm ((param (x,t)).val,0)

namespace Tube
variable (T : Tube A v U W)

theorem inverse (y : T.L) :
    (y.val,0) ∈ T.ambient.target ∧ T.ambient.symm (y.val,0) =
      ((T.param.symm y).1.val,(T.param.symm y).2.val) ∧ InFrame A T.ambient.symm (y.val,0) := by
  obtain ⟨⟨x,t⟩,rfl⟩ := T.param.surjective y
  obtain ⟨m,r,_,s⟩ := T.realizes x t
  rw [T.param.symm_apply_apply]
  exact ⟨r ▸ T.ambient.map_source m,r ▸ T.ambient.left_inv m,s⟩

theorem formula_207 :
    frontier (U : Set X) = {x | x ∈ T.L ∧ v x = 0} ∧
    (U : Set X) ∩ (T.L : Set X) = {x | x ∈ T.L ∧ v x < 0} := by
  constructor <;> ext x
  · exact ⟨fun h => ⟨T.mem h,(T.valid (T.mem h)).1.mp h⟩,
      fun h => (T.valid h.1).1.mpr h.2⟩
  exact ⟨fun h => ⟨h.2,(T.valid h.2).2.1.mp h.1⟩,
    fun h => ⟨(T.valid h.1).2.1.mpr h.2,h.1⟩⟩

theorem strict : CkStrictOn A 2 v T.L := fun _ h => (T.valid h).2.2.2
theorem regular : ∀ x ∈ T.L, Regular A v x := fun _ h => (T.valid h).2.2.1

end Tube

end ANNS.ChapterIII.Bumping.Collar
