module

public import ANNS.ChapterIII.DivisorSectionPull
public import ANNS.ChapterIII.CartierUnderProducts

/-! # ANNS III.2.70. The germ criterion and local fractions allowed by the definition -/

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

def CanPull (φ : T ⟶ R) (D : Divisor R) : Prop :=
  ∀ y : T.space, ∃ v, Carries (sharp φ y) (value R (φ.val.base y) D) v

def IsPull (φ : T ⟶ R) (D : Divisor R) (F : Divisor T) : Prop :=
  ∀ y : T.space, Carries (sharp φ y) (value R (φ.val.base y) D) (value T y F)

def Presentation (φ : T ⟶ R) (D : Divisor R) (y : T.space) : Prop :=
  ∃ (U : Opens R.space) (s t : Sections R.space U)
    (hs : Regular R s) (ht : Regular R t),
    Defines D (liftUnit hs / liftUnit ht) ∧
    ∃ (Z : Opens T.space) (_ : y ∈ Z) (i : Z ≤ pre φ U),
      Regular T (read φ i s) ∧ Regular T (read φ i t)

theorem presentation (h : IsComplexSpace R) (k : IsComplexSpace T) (H : CanPull φ D)
    (y : T.space) : Presentation φ D y := by
  obtain ⟨_,a,b,ha,hb,l,m,e,_⟩ := H y
  obtain ⟨U,hu,s,t,hs,ht,es,et,hd⟩ := represent h ha hb e
  obtain ⟨V,hv,i,hi⟩ := reg_read (s := s) k hu (by rw [es]; exact l)
    (φ := φ) (y := y)
  obtain ⟨W,hw,j,hj⟩ := reg_read (s := t) k hu (by rw [et]; exact m)
    (φ := φ) (y := y)
  exact ⟨U,s,t,hs,ht,hd,V ⊓ W,⟨hv,hw⟩,inf_le_left.trans i,shrink hi inf_le_left,
    shrink hj inf_le_right⟩

theorem carries_read {s : Sections R.space U} (hs : Regular R s) (i : Z ≤ pre φ U)
    (hr : Regular T (read φ i s)) (p : Z) :
    Carries (sharp φ p.val) (classAt R (U := U) ⟨_,i p.property⟩ (liftUnit hs))
      (classAt T p (liftUnit hr)) := by
  rw [class_lift,class_lift]
  have k := hr p
  rw [germ_read] at k
  exact (pos_eq k (hr p) (germ_read i s p.property).symm) ▸ Carries.of_positive _ k

theorem carries_pair {s t : Sections R.space U} {hs : Regular R s} {ht : Regular R t}
    (hd : Defines D (liftUnit hs / liftUnit ht))
    (i : Z ≤ pre φ U) (a : Regular T (read φ i s)) (b : Regular T (read φ i t)) (p : Z) :
    Carries (sharp φ p.val) (value R (φ.val.base p.val) D)
      (classAt T p (liftUnit a / liftUnit b)) := by
  rw [← defines_iff.mp hd ⟨_,i p.property⟩,map_div,map_div]
  exact (carries_read hs i a p).div (carries_read ht i b p)

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
