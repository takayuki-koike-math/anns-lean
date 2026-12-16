module

public import ANNS.ChapterII.GeometricDescentChange

/-! # ANNS II.3.103. Turn an atlas into a sheaf cocycle and recover its transitions on every overlap. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

variable {ι : Type} (c : CousinData.Cocycle ι S (ComplexGL r))

def patch (i : ι) : Opens S := ⟨c.U i,c.isOpen_U i⟩

def IsRegular (B : Functions S) : Prop :=
  ∀ i j, RegularGL B (patch c i ⊓ patch c j) (c.transition i j)

theorem continuous_regular : IsRegular c (Functions.continuous S) :=
  fun i j ↦ regular_continuous _ (c.continuousOn_transition i j)

def sheafData (h : IsRegular c B) : Cocycle (space B) r where
  I := ι
  U := patch c
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (c.cover x))
  matrix i j := sectionGL B _ (c.transition i j) (h i j)
  cocycle i j k := by
    dsimp only
    apply evaluate_ext
    intro x
    rw [map_mul,evaluate_res,evaluate_res,evaluate_res,sectionGL_value,sectionGL_value,sectionGL_value]
    exact c.cocycle i j k x.val x.property.1.1 x.property.1.2 x.property.2

theorem recover_overlap (h : IsRegular c B) (i j : ι) (x : S) (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    (cocycle (sheafData c h)).transition i j x = c.transition i j x := by
  change evaluateOn B (sectionGL B (patch c i ⊓ patch c j) _ (h i j)) x = _
  rw [evaluateOn_mem _ (show x ∈ patch c i ⊓ patch c j from ⟨hi,hj⟩),sectionGL_value]

def identityChange (h : IsRegular c B) :
    CousinData.Change (cocycle (sheafData c h)) c ι where
  W := c.U
  opened := c.isOpen_U
  cover := c.cover
  l := id
  r := id
  left _ := Set.Subset.rfl
  right _ := Set.Subset.rfl
  ψ _ _ := 1
  cont _ := continuousOn_const

theorem recover_compatible (h : IsRegular c B) : (identityChange c h).Compatible := by
  intro i j x hi hj
  change 1 * (cocycle (sheafData c h)).transition i j x * (1 : ComplexGL r)⁻¹ = c.transition i j x
  rw [one_mul,inv_one,mul_one,recover_overlap c h i j x hi hj]

theorem recover (h : IsRegular c B) :
    CousinData.GaugeRelated (cocycle (sheafData c h)) c :=
  CousinData.gauge_of_change (identityChange c h) (recover_compatible c h)

end ANNS.ChapterII.Ringed.GeometricDescent
