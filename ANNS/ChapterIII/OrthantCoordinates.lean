module

public import ANNS.ChapterIII.SparsePrism
public import ANNS.ChapterIII.PrismUniqueness
public import ANNS.ChapterIII.UnitIntervals

/-! # Locally finite subdivisions away from an induced subcomplex

Divide by the total barycentric weight outside the deleted vertex set.
On each original simplex this makes the complement a product of a
simplex and a nonnegative orthant, with coordinate restrictions on overlaps.
Vertices in the new triangulation are pairs consisting of a surviving
vertex and a tuple of nonnegative integers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Orthant

open Prism

variable {D : Set ι} {t r : Finset ι} {x y : ι → ℝ}


def Factor (ι : Type) : Option ι → Type
  | none => ι
  | some _ => ℕ

instance [LinearOrder ι] (j : Option ι) : LinearOrder (Factor ι j) :=
  match j with
  | none => inferInstanceAs (LinearOrder ι)
  | some _ => inferInstanceAs (LinearOrder ℕ)

abbrev Label (ι : Type) := (j : Option ι) → Factor ι j

def base (v : Label ι) : ι := v none
def level (i : ι) (v : Label ι) : ℕ := v (some i)

variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

structure Valid (D : Set ι) (s : Finset (Label ι)) : Prop where
  chain : Sorted s
  start : ∀ v ∈ s, base v ∉ D
  off : ∀ v ∈ s, ∀ i ∉ D, level i v = 0
  small : ∀ i, Intervals.width (level i) s

structure Above (t : Finset ι) (s : Finset (Label ι)) : Prop where
  start : ∀ v ∈ s, base v ∈ t
  off : ∀ v ∈ s, ∀ i ∉ t, level i v = 0

omit [LinearOrder ι] in
theorem Above.mono (h : Above t s) (hr : t ⊆ r) : Above r s :=
  ⟨fun _ hv => hr (h.start _ hv),fun _ hv i hi => h.off _ hv i (mt (@hr i) hi)⟩

def raw (D : Set ι) (s : Finset (Label ι)) (w : Label ι → ℝ) (i : ι) : ℝ :=
  if i ∈ D then Intervals.height (level i) s w else marginal s w none i

theorem raw_continuous (D : Set ι) (s : Finset (Label ι)) : Continuous (raw D s) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ D
  · simp only [raw,ite_eq_left hi]
    exact continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const
  simp only [raw,ite_eq_right hi]
  exact (continuous_apply i).comp (marginal_continuous s none)

theorem raw_nonneg (D : Set ι) (hw : w ∈ closedFace s) (i : ι) : 0 ≤ raw D s w i :=
  ite_nonneg (Intervals.nonneg _ hw) ((marginal_face hw none).1 i)

omit [LinearOrder ι] in
theorem height_zero {i : ι} (h : ∀ v ∈ s, level i v = 0) :
    Intervals.height (level i) s w = 0 :=
  Finset.sum_eq_zero (fun v hv => by simp [h v hv])

theorem raw_off (D : Set ι) (ha : Above t s) (hw : w ∈ closedFace s) (i : ι) (hi : i ∉ t) :
    raw D s w i = 0 := by
  by_cases hd : i ∈ D
  · rw [raw,ite_eq_left hd]
    exact height_zero (fun _ hv => ha.off _ hv _ hi)
  rw [raw,ite_eq_right hd]
  apply (marginal_face hw none).2.1
  intro h
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
  exact hi ((show base v = i from e) ▸ ha.start _ hv)

def outside (t : Finset ι) (D : Set ι) := t.filter fun i => i ∉ D

theorem raw_one (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s) :
    ∑ i ∈ outside t D, raw D s w i = 1 := by
  have hx : projected s none ⊆ outside t D := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨ha.start _ hv,hs.start _ hv⟩
  refine Eq.trans ?_ (closedFace_mono hx (marginal_face hw none)).2.2
  exact Finset.sum_congr rfl (fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2)

theorem raw_subset (D : Set ι) (h : s ⊆ u) (hw : w ∈ closedFace s) :
    raw D s w = raw D u w := by
  funext i
  rw [raw,raw,marginal_subset h hw.2.1]
  congr 1
  exact Finset.sum_subset h (fun v _ hv => by rw [hw.2.1 _ hv,zero_mul])

theorem raw_unique (hs : Valid D s) (hu : Valid D u)
    (hw : w ∈ closedFace s) (hz : z ∈ closedFace u)
    (he : raw D s w = raw D u z) : w = z := by
  apply Prism.unique hs.chain hu.chain hw hz
  funext j a
  cases j with
  | none =>
    change ι at a
    by_cases ha : a ∈ D
    · have h₀ (v : Finset (Label ι)) (h : Valid D v) (b : Label ι → ℝ) :
          marginal v b none a = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right
          (fun e => h.start i hi ((show base i = a from e).symm ▸ ha))
      rw [h₀ _ hs,h₀ _ hu]
    simpa only [raw,ite_eq_right ha] using congrFun he a
  | some i =>
    apply Intervals.unique (hs.small i) (hu.small i) hw hz
    by_cases hi : i ∈ D
    · simpa only [raw,ite_eq_left hi] using congrFun he i
    rw [height_zero (fun v hv => hs.off v hv _ hi),
      height_zero (fun v hv => hu.off v hv _ hi)]

end Orthant
end ANNS.ChapterIII.Triangulations
