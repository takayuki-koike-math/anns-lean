module

public import ANNS.ChapterII.GeometricDescentGauge

/-! # ANNS II.3.103. Regular changes of frames characterize isomorphisms of the glued sheaves. -/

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

variable {ι κ : Type} {a : CousinData.Cocycle ι S (ComplexGL r)}
    {b : CousinData.Cocycle κ S (ComplexGL r)}

variable (ha : IsRegular a B) (hb : IsRegular b B)

theorem original_compatible (u : (sheafData a ha).Gauge (sheafData b hb)) :
    (original ha hb u).Compatible := by
  let w := (changeOf u.change).pointCover
  intro i j x hi hj
  have e := (changeOf u.change).compatible_pointCover (changeOf_compatible _) i j x hi hj
  have el := recover_overlap a ha (w.l i) (w.l j) x (w.left i hi) (w.left j hj)
  have er := recover_overlap b hb (w.r i) (w.r j) x (w.right i hi) (w.right j hj)
  exact (congrArg (fun z ↦ w.ψ i x * z * (w.ψ j x)⁻¹) el.symm).trans (e.trans er)

theorem related_iff (hB : Local B) :
    Related B a b ↔ Nonempty ((sheafData a ha).Gauge (sheafData b hb)) := by
  constructor
  · rintro ⟨w,h,k⟩
    exact ⟨(regularChange ha hb w h k).direct⟩
  · rintro ⟨u⟩
    refine ⟨original ha hb u,original_compatible ha hb u,fun i ↦ ?_⟩
    exact hB.regular_evaluateOn (u.ψ ((changeOf u.change).cover i).choose)

theorem related_iff_iso (hB : Local B) :
    Related B a b ↔ Nonempty ((sheafData a ha).moduleSheaf ≅ (sheafData b hb).moduleSheaf) :=
  (related_iff ha hb hB).trans (Cocycle.iso_iff _ _).symm

theorem recover_matrix (A : Cocycle (space B) r) (h : IsRegular (cocycle A) B) :
    (sheafData (cocycle A) h).matrix = A.matrix := by
  funext i j
  apply evaluate_ext
  intro x
  exact (sectionGL_value _ (h i j) x).trans (evaluateOn_mem (A.matrix i j) x.property)

theorem recover_sheafData (A : Cocycle (space B) r) (h : IsRegular (cocycle A) B) :
    sheafData (cocycle A) h = A := by
  have he := recover_matrix A h
  cases A with
  | mk I U cover m z =>
    simp only [sheafData,cocycle,patch] at he ⊢
    congr

end ANNS.ChapterII.Ringed.GeometricDescent
