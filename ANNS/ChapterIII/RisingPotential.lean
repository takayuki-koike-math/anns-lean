module

public import ANNS.ChapterIII.SmoothStrictMaximum

/-! # ANNS §2.10. A strict smooth potential separating two levels of a continuous exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Smoothing

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Mollifier ANNS
variable {U V K : Set (H n)} {x : H n} {r c d b : ℝ} {f g : H n → ℝ}

structure Data (Ω : Opens (H n)) (v : H n → ℝ) : Prop where
  cont : ContinuousOn v Ω
  psh : Psh Ω (Plane.ofReal v)
  exhausts : Exhausts (v ∘ (Subtype.val : Ω → H n))

def below (Ω : Opens (H n)) (v : H n → ℝ) (c : ℝ) : Set (H n) :=
  (Ω : Set (H n)) ∩ v ⁻¹' Iio c

def upto (Ω : Opens (H n)) (v : H n → ℝ) (c : ℝ) : Set (H n) :=
  (Ω : Set (H n)) ∩ v ⁻¹' Iic c

theorem below_mono (h : c ≤ d) : below Ω v c ⊆ below Ω v d :=
  fun _ e => ⟨e.1,lt_of_lt_of_le e.2 h⟩

theorem upto_below (h : c < d) : upto Ω v c ⊆ below Ω v d :=
  fun _ e => ⟨e.1,lt_of_le_of_lt e.2 h⟩

theorem Data.open_below (a : Data Ω v) (c : ℝ) : IsOpen (below Ω v c) :=
  a.cont.isOpen_inter_preimage Ω.isOpen isOpen_Iio

theorem Data.compact (a : Data Ω v) (c : ℝ) : IsCompact (upto Ω v c) := by
  have e : upto Ω v c = (Subtype.val : Ω → H n) '' {x : Ω | (v ∘ Subtype.val) x ≤ c} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  rw [e]
  exact (closed_levels a.exhausts a.cont.domRestrict c).image continuous_subtypeVal

/-- A large positive multiple of a local regularization gives a gap on
    both sides of a strip. The parameter B can depend on the previous stage. -/
theorem Data.separate (a : Data Ω v) (j B : ℝ) :
    ∃ g : H n → ℝ, Good (below Ω v (j+1)) g ∧
      (∀ x ∈ upto Ω v (j-2), 2 < Strict.square x - g x) ∧
      ∀ x ∈ below Ω v (j+1), j-1 ≤ v x → B + 2 < g x - Strict.square x := by
  have k : below Ω v (j+1) ⊆ upto Ω v (j+1) :=
    fun _ h => ⟨h.1,(show v _ < j+1 from h.2).le⟩
  obtain ⟨u,s,p,l,h⟩ := compact_approximation a.psh a.cont (a.open_below (j+1))
    k (a.compact _) inter_subset_left (a.compact (j-2)) (upto_below (by linarith))
    (ε := 1/4) (by norm_num)
  let R := 4*(|B|+3)
  have t : 0 < R := by unfold R; positivity
  refine ⟨rising u R (j-3/2),rising_good (a.open_below _) s p t _,?_,?_⟩
  · intro x hx
    have z : u x - (j-3/2) < -(1/4) := by linarith [h x hx,show v x ≤ j-2 from hx.2]
    have d := mul_lt_mul_of_pos_left z t
    unfold rising
    unfold R at *
    linarith [abs_nonneg B]
  · intro x hx hx'
    have z : 1/2 ≤ u x - (j-3/2) := by linarith [l x hx]
    have d := mul_le_mul_of_nonneg_left z t.le
    unfold rising
    unfold R at *
    linarith [le_abs_self B,abs_nonneg B]

end ANNS.ChapterIII.Cartan.Smoothing

