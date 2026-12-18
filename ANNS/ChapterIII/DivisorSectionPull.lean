module

public import ANNS.ChapterIII.DivisorEquationGerm

/-! # ANNS III.2.70. Pullback of holomorphic equations on a subopen of the inverse image -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

abbrev pre (φ : T ⟶ R) (U : Opens R.space) : Opens T.space := (Opens.map φ.val.base).obj U

abbrev sharp (φ : T ⟶ R) (y : T.space) :
    LocalRing R (φ.val.base y) →+* LocalRing T y := (φ.val.stalkMap y).hom

def read (φ : T ⟶ R) (i : Z ≤ pre φ U) :
    Sections R.space U →+* Sections T.space Z :=
  (cut i).comp (φ.val.c.app (op U)).hom

theorem germ_read (i : Z ≤ pre φ U) (s : Sections R.space U) (hy : y ∈ Z) :
    germAt T hy (read φ i s) = sharp φ y (germAt R (i hy) s) := by
  rw [read,RingHom.comp_apply,germ_cut]
  exact (PresheafedSpace.stalkMap_germ_apply φ.val.toHom U y (i hy) s).symm

theorem reg_read {s : Sections R.space U} (h : IsComplexSpace T) (hy : φ.val.base y ∈ U)
    (hs : sharp φ y (germAt R hy s) ∈ (LocalRing T y)⁰) :
    ∃ (Z : Opens T.space) (_ : y ∈ Z) (i : Z ≤ pre φ U), Regular T (read φ i s) := by
  have H : germAt T (show y ∈ pre φ U from hy) (φ.val.c.app (op U) s) ∈
      (LocalRing T y)⁰ := (PresheafedSpace.stalkMap_germ_apply φ.val.toHom U y hy s) ▸ hs
  obtain ⟨Z,i,hz,hZ⟩ := regular_near h.coherent _ H
  exact ⟨Z,hz,i,hZ⟩

theorem shrink {s : Sections R.space U} {W : Opens T.space}
    {i : Z ≤ pre φ U} (hs : Regular T (read φ i s)) (j : W ≤ Z) :
    Regular T (read φ (j.trans i) s) := by
  intro p
  rw [germ_read]
  have H := hs ⟨p.val,j p.property⟩
  rw [germ_read] at H
  exact H

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
