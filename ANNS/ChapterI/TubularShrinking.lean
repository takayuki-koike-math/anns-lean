module

public import ANNS.ChapterI.TubularRadius

/-! # Global injectivity after shrinking, ANNS I.8.4, p. 116

This proves the quantitative noncompact shrinking argument. Local injectivity
on tubes is the local hypothesis; the radius and the globally injective open
neighborhood are constructed here. Applying it to the normal exponential map
still needs the geometric construction of that map and its local inverse.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric

namespace ANNS.TubularRadius

variable {B V C : Type*} [MetricSpace B] [MetricSpace C]
    (π : V → B) (ν : V → ℝ) (F : V → C) (N : Set V) (ι : B → C)

def shrunk : Set V := {v | v ∈ N ∧ ν v < radius π ν F N (π v)/8 ∧
  dist (F v) (ι (π v)) < radius π ν F N (π v)/8}

theorem injOn_shrunk (hι : Isometry ι)
    (h : ∀ y,∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    InjOn F (shrunk π ν F N ι) := by
  intro v hv w hw he
  let y := π v
  let z := π w
  let r := radius π ν F N
  have hry : 0<r y := radius_pos π ν F N y (h y)
  have hrzy : r z ≤ r y+dist y z := by
    simpa only [dist_comm z y] using radius_le_add π ν F N h z y
  have hdist : dist y z < (r y+r z)/8 := by
    have ht := dist_triangle (ι y) (F v) (ι z)
    rw [hι.dist_eq] at ht
    have hvd := hv.2.2
    have hwd := hw.2.2
    rw [← he] at hwd
    rw [dist_comm (F v) (ι (π v))] at hvd
    change dist (ι y) (F v)<r y/8 at hvd
    change dist (F v) (ι z)<r z/8 at hwd
    linarith
  have hsmall : dist y z < 2*r y/7 := by linarith
  have hvT : v ∈ tube π ν y (r y/2) := by
    exact ⟨by change dist y y<r y/2; rw [dist_self]; positivity,
      by have hh := hv.2.1; change ν v<r y/8 at hh; linarith⟩
  have hwT : w ∈ tube π ν y (r y/2) := by
    constructor
    · change dist z y<r y/2
      rw [dist_comm]
      linarith
    · have hh := hw.2.1
      change ν w<r z/8 at hh
      linarith
  have ha := admissible_of_lt_radius π ν F N y (h y) (half_pos hry) (half_lt_self hry)
  exact ha.2.2.2 hvT hwT he

variable [TopologicalSpace V]

theorem isOpen_shrunk (hι : Continuous ι) (hπ : Continuous π)
    (hν : Continuous ν) (hF : Continuous F)
    (hN : IsOpen N)
    (h : ∀ y,∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    IsOpen (shrunk π ν F N ι) := by
  have hr : Continuous (fun v ↦ radius π ν F N (π v)/8) :=
    ((radius_lipschitz π ν F N h).continuous.comp hπ).div_const 8
  exact hN.inter ((isOpen_lt hν hr).inter (isOpen_lt (hF.dist (hι.comp hπ)) hr))

omit [TopologicalSpace V] in
theorem zero_mem_shrunk (σ : B → V) (hπσ : ∀ y,π (σ y)=y)
    (hνσ : ∀ y,ν (σ y)=0) (hFσ : ∀ y,F (σ y)=ι y) (hNσ : ∀ y,σ y ∈ N)
    (h : ∀ y,∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) (y : B) :
    σ y ∈ shrunk π ν F N ι := by
  refine ⟨hNσ y,?_,?_⟩
  · rw [hνσ,hπσ]
    exact div_pos (radius_pos π ν F N y (h y)) (by norm_num)
  · rw [hFσ,hπσ,dist_self]
    exact div_pos (radius_pos π ν F N y (h y)) (by norm_num)

end ANNS.TubularRadius
