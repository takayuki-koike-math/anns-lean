module

public import ANNS.ChapterIII.SurfaceStrictFaces

/-! # ANNS III.2.141. Integral cocycle supported by a single triangle of a two-dimensional nerve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

def OrderTwo (U : ι → Set X) :=
  ∀ ⦃x i j k l⦄,x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k

def step (i j : ι) : ℤ := if i < j then 1 else if j < i then -1 else 0

theorem step_same (i : ι) : step i i = 0 := by simp [step]

theorem step_swap (i j : ι) : step i j = -step j i := by
  rcases lt_trichotomy i j with e|rfl|e
  · simp [step,e,e.not_gt]
  · simp [step]
  simp [step,e,e.not_gt]

def orient (i j k : ι) := step j k - step i k + step i j

theorem orient_distinct (h : orient i j k ≠ 0) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [orient,step_same] at h
  · rintro rfl
    rw [orient,step_same,step_swap j i] at h
    exact h (by abel)
  rintro rfl
  simp [orient,step_same] at h

theorem orient_one (h : i < j) (g : j < k) : orient i j k = 1 := by
  rw [orient,step,ite_eq_left g,step,ite_eq_left (h.trans g),step,ite_eq_left h]
  decide

def Face.has (f : Face U) (i : ι) := i = f.a ∨ i = f.b ∨ i = f.c

def mass (f : Face U) (i j k : ι) :=
  if f.has i ∧ f.has j ∧ f.has k then orient i j k else 0

theorem mass_iff (f t : Face U) :
    mass f t.a t.b t.c = if t = f then 1 else 0 := by
  have e : (f.has t.a ∧ f.has t.b ∧ f.has t.c) ↔ t = f := by
    constructor
    · have := t.ab
      have := t.bc
      have := f.ab
      have := f.bc
      unfold Face.has
      grind [Face.ext]
    rintro rfl
    simp [Face.has]
  simp only [mass,e,orient_one t.ab t.bc]

theorem mass_four (h : OrderTwo U) (f : Face U) (hi : x ∈ U i) (hj : x ∈ U j)
    (hk : x ∈ U k) (hl : x ∈ U l) (hne : mass f i j k ≠ 0) :
    f.has i ∧ f.has j ∧ f.has k ∧ f.has l := by
  unfold mass at hne
  split at hne
  · rename_i hv
    have hd := orient_distinct hne
    rcases h hi hj hk hl hd.1 hd.2.1 hd.2.2 with rfl|rfl|rfl <;>
      exact ⟨hv.1,hv.2.1,hv.2.2,by first | exact hv.1 | exact hv.2.1 | exact hv.2.2⟩
  exact (hne rfl).elim

end ANNS.ChapterIII.SurfaceDegree