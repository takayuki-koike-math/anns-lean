module

public import ANNS.ChapterII.GeometricDescentLocal

/-! # ANNS II.3.103. The regular gauge relation uses the same refinements as I.7.26. -/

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

def Related (B : Functions S) (a : CousinData.Cocycle ι S (ComplexGL r))
    (b : CousinData.Cocycle κ S (ComplexGL r)) : Prop :=
  ∃ w : CousinData.Change a b S, w.Compatible ∧ ∀ i, RegularGL B (domain w i) (w.ψ i)

theorem related_iff_entries (hB : Local B) :
    Related B a b ↔ ∃ w : CousinData.Change a b S, w.Compatible ∧
      ∀ i, entries B (domain w i) (fun x ↦ (w.ψ i x).val) := by
  unfold Related
  simp only [hB.regular_iff]

theorem related_continuous :
    Related (Functions.continuous S) a b ↔ CousinData.GaugeRelated a b :=
  ⟨fun ⟨w,h,_⟩ ↦ ⟨w,h⟩,fun ⟨w,h⟩ ↦ ⟨w,h,fun i ↦ regular_continuous _ (w.cont i)⟩⟩

variable (ha : IsRegular a B) (hb : IsRegular b B)

def regularChange (w : CousinData.Change a b S) (hw : w.Compatible)
    (h : ∀ i, RegularGL B (domain w i) (w.ψ i)) :
    (sheafData a ha).Change (sheafData b hb) S where
  W := domain w
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (w.cover x))
  l := w.l
  rgt := w.r
  left := w.left
  right := w.right
  ψ i := sectionGL B _ (w.ψ i) (h i)
  compatible i j T p q := by
    apply evaluate_ext
    intro x
    rw [map_mul,map_mul,evaluate_res,evaluate_res,sectionGL_value,sectionGL_value]
    unfold Cocycle.g
    rw [evaluate_res,evaluate_res]
    have e := w.compatible_iff.mp hw i j x.val (p x.property) (q x.property)
    refine Eq.trans ?_ (Eq.trans e ?_)
    · exact congrArg (w.ψ i x.val * ·) (sectionGL_value _ (ha (w.l i) (w.l j))
        ⟨x.val,w.left i (p x.property),w.left j (q x.property)⟩)
    · exact congrArg (· * w.ψ j x.val) (sectionGL_value _ (hb (w.r i) (w.r j))
        ⟨x.val,w.right i (p x.property),w.right j (q x.property)⟩).symm

def original (u : (sheafData a ha).Gauge (sheafData b hb)) :
    CousinData.Change a b S where
  W := (changeOf u.change).pointCover.W
  opened := (changeOf u.change).pointCover.opened
  cover := (changeOf u.change).pointCover.cover
  l := (changeOf u.change).pointCover.l
  r := (changeOf u.change).pointCover.r
  left := (changeOf u.change).pointCover.left
  right := (changeOf u.change).pointCover.right
  ψ := (changeOf u.change).pointCover.ψ
  cont := (changeOf u.change).pointCover.cont

end ANNS.ChapterII.Ringed.GeometricDescent
