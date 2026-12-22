module

public import ANNS.ChapterIII.MarkedThresholdReplace

/-! # ANNS III.2.71–72. A strict fall in the number of highest priority incidence subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set
open scoped Classical
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

set_option maxRecDepth 5400
namespace Threshold
variable {ι : Type} {E : Faces ι} {F : Faces (Option ι)} {u : ι → ℕ}
    {i : ι} {C D : Finset ι} {m n k d N p q : ℕ}
variable {B : Finset (Option ι)}

theorem Eligible.before (g : Eligible F (divideAt C u m) m B) (t : Refines E C F)
    (w : ∀ i ∈ C, divideAt C u m none < u i) :
    ∃ i, some i ∉ B ∧ divideAt C u m none < u i ∧
      Eligible E u m (B.image (replaceBy i)) := by
  obtain ⟨s,hs,e⟩ := g.occurs
  obtain ⟨a,ha,r,h,i,hi,v⟩ := t s hs
  have k : some i ∉ B := fun f => v (e f)
  refine ⟨i,k,w i hi,⟨a,ha,?_⟩,Finset.card_image_le.trans g.small,
    g.weight.trans (replace_sum k (w i hi))⟩
  intro j hj
  obtain ⟨_|p,hp,rfl⟩ := Finset.mem_image.mp hj
  · exact h (e hp) hi
  exact r p (e hp)

theorem Bounded.after (b : Bounded E u m N p) (v : ∀ i, u i ≤ N)
    (c : Eligible E u m C) (h : p ≤ priority N m u C) (t : Refines E C F) :
    Bounded F (divideAt C u m) m N p := by
  intro B g
  obtain ⟨i,k,w,a⟩ := g.before t (fun _ => b.exceptional v c h)
  exact (replace_weak k w).trans (b _ a)

def topFaces (E : Faces ι) (u : ι → ℕ) (m N p : ℕ) : Set (Finset ι) :=
  {C | Eligible E u m C ∧ p ≤ priority N m u C}

theorem Bounded.topFaces_after (b : Bounded E u m N p) (v : ∀ i, u i ≤ N)
    (c : Eligible E u m C) (h : p ≤ priority N m u C) (t : Refines E C F) :
    topFaces F (divideAt C u m) m N p ⊂
      (fun D : Finset ι => D.image some) '' topFaces E u m N p := by
  constructor
  · rintro B ⟨g,r⟩
    obtain ⟨i,k,w,a⟩ := g.before t (fun _ => b.exceptional v c h)
    have e : none ∉ B :=
      fun f => (replace_strict k w f).not_ge ((b _ a).trans r)
    exact ⟨_,⟨a,r.trans (replace_weak k w)⟩,replace_old e⟩
  intro f
  have g : C.image some ∈ topFaces F (divideAt C u m) m N p := f ⟨C,⟨c,h⟩,rfl⟩
  obtain ⟨s,hs,e⟩ := g.1.occurs
  obtain ⟨_,_,_,_,i,hi,v⟩ := t s hs
  exact v (e (Finset.mem_image_of_mem some hi))

theorem Bounded.drop [Finite ι] (b : Bounded E u m N p) (v : ∀ i, u i ≤ N)
    (c : Eligible E u m C) (h : p ≤ priority N m u C) (t : Refines E C F) :
    (topFaces F (divideAt C u m) m N p).ncard < (topFaces E u m N p).ncard :=
  by
  let _ : Finite (Finset ι) := Finite.of_injective (fun C : Finset ι => (C : Set ι)) Finset.coe_injective
  exact (ncard_lt_ncard (b.topFaces_after v c h t)).trans_le
    (ncard_image_le (s := topFaces E u m N p))

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
