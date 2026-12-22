module

public import ANNS.ChapterIII.BumpSite

/-! # ANNS III.2.158. A single enlargement preserving all the local inequalities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}

namespace Site

theorem continuousOn (s : Site A) (h : s.Good v) : ContinuousOn v s.dom := by
  intro x hx
  have u := (h _ (ball_subset_closedBall hx.2)).1.continuousAt
  have c := u.comp (s.b.a.e.continuousAt hx.1)
  apply c.continuousWithinAt.congr
  · intro y hy
    exact congrArg v (s.b.a.e.left_inv hy.1).symm
  exact congrArg v (s.b.a.e.left_inv hx.1).symm

/-- Make the new open set by changing the inequality only on this ball. -/
def enlarge (s : Site A) (V : Opens X) (h : s.Good w) : Opens X :=
  V ⊔ ⟨(s.dom : Set X) ∩ w ⁻¹' Iio 0,
    (s.continuousOn h).isOpen_inter_preimage s.dom.isOpen isOpen_Iio⟩

theorem mem_enlarge {s : Site A} {h : s.Good w} {x : X} :
    x ∈ s.enlarge V h ↔ x ∈ V ∨ x ∈ s.dom ∧ w x < 0 := Iff.rfl

theorem formula (s : Site A) (V : Opens X) (h : s.Good w) :
    s.enlarge V h = V ⊔ (s.enlarge V h ⊓ s.dom) := by
  ext x
  change (x ∈ V ∨ x ∈ s.dom ∧ w x < 0) ↔
    x ∈ V ∨ (x ∈ V ∨ x ∈ s.dom ∧ w x < 0) ∧ x ∈ s.dom
  tauto

end Site

structure Valid (P : ι → Site A) (v : X → ℝ) (U : Opens X) : Prop where
  good : ∀ i, (P i).Good v
  desc : ∀ i, (P i).Describes v U

def lower (s : Site A) (t : ℝ) (v : X → ℝ) : X → ℝ :=
  fun x => v x - t * s.bump x

theorem lower_le (s : Site A) {t : ℝ} (ht : 0 ≤ t) (v : X → ℝ) :
    lower s t v ≤ v := fun x => sub_le_self _ (mul_nonneg ht (s.b.nonneg x))

theorem Valid.enlarge (e : Valid P v V) (j : ι) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, (P i).Good (lower (P j) t v)) :
    Valid P (lower (P j) t v) ((P j).enlarge V (h j)) := by
  refine ⟨h,?_⟩
  intro i x hx
  rw [Site.mem_enlarge,e.desc i x hx]
  constructor
  · rintro (m|m)
    · exact lt_of_le_of_lt (lower_le (P j) ht v x) m
    exact m.2
  intro m
  by_cases b : (P j).bump x = 0
  · exact Or.inl (by simpa only [lower,b,mul_zero,sub_zero] using m)
  exact Or.inr ⟨(P j).b.localized _ b,m⟩

theorem Valid.small [Finite ι] [T2Space X] (e : Valid P v V) (d : Coordinates A) (j : ι) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, (P i).Good (lower (P j) t v) := by
  have u : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (P i).Good (lower (P j) t v) :=
    eventually_all.mpr fun i => (P i).perturb (e.good i) (P j).bump ((P j).b.smooth_two d)
  exact (Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
    (u.filter_mono nhdsWithin_le_nhds)).exists

end ANNS.ChapterIII.Bumping.Support

