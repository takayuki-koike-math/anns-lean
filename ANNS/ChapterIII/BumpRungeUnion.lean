module

public import ANNS.ChapterIII.BumpCorrection

/-! # ANNS III.2.181. Approximation after gluing one bump with prescribed exterior values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
attribute [local instance] localCompact
variable (p : Atlas A)

theorem glue (f : Hol A U u) (g : Hol A V v) (m : ∀ x ∈ (U ⊓ V : Opens X), u x = v x) :
    ∃ w : X → ℂ, Hol A (U ⊔ V) w ∧ EqOn u w U ∧ EqOn v w V := by
  let z (x : X) := if x ∈ U then u x else v x
  have i : EqOn u z U := fun _ hx => (ite_eq_left hx).symm
  have j : EqOn v z V := by
    intro x hx
    by_cases h : x ∈ U
    · exact (m x ⟨h,hx⟩).symm.trans (i h)
    exact (ite_eq_right h).symm
  refine ⟨z,hol_local ?_,i,j⟩
  intro x hx
  rcases (show x ∈ U ∨ x ∈ V from hx) with e|e
  · exact ⟨U,le_sup_left,e,f.congr i⟩
  exact ⟨V,le_sup_right,e,g.congr j⟩

theorem sub_error (f g : space p U) (j : x ∈ U) :
    ‖extend (f-g).val x - extend f.val x‖ = ‖extend g.val x‖ := by
  rw [extend_sub p _ _ j,sub_right_comm,sub_self,zero_sub,norm_neg]

variable [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
include p

theorem approximates_union (l : Coordinates A) (z : Controlled A (U ⊔ V))
    (b : Approximates A (U ⊓ V) V) : Approximates A U (U ⊔ V) := by
  refine ⟨le_sup_left,?_⟩
  intro u f K k i D d j o g r hr
  have j₀ : D ⊆ V := by
    intro x hx
    exact (show x ∈ U ∨ x ∈ V from j hx).resolve_left fun q => Set.disjoint_left.mp o q hx
  let a := realize p f
  obtain ⟨t,s,h⟩ := b.sequence p (restrict p (inf_le_left : U ⊓ V ≤ U) a)
    d j₀ (o.mono_left inter_subset_left) g (half_pos hr)
  have c := small_splittings p l z b k i d.isCompact j₀ (half_pos hr)
  obtain ⟨n,y,w,m,v,e⟩ := ((difference_tendsto p a s).eventually c).exists
  obtain ⟨u₁,l₁,l₂,l₃⟩ := glue (holomorphic p (a-y)) (holomorphic p (t n-w))
    (correct p m)
  refine ⟨u₁,l₁,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← l₂ (i hx),← realize_val p f (i hx),sub_error p _ _ (i hx)]
    exact (v x hx).trans (half_le_self hr.le)
  rw [← l₃ (j₀ hx)]
  exact norm_step ((sub_error p (t n) w (j₀ hx)).trans_le (e x hx)) (h n x hx)

end ANNS.ChapterIII.Bumping.Runge
