module

public import ANNS.ChapterIII.SingularClosed
public import ANNS.ChapterIII.BumpRungeUnion

/-! # ANNS III.2.157. Union across a Runge overlap on a reduced space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ}
open Metric
attribute [local instance] localCompact
variable [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] (p : Atlas A)
include p

/-- Openness and surjectivity for a controlled union. -/
theorem splitting (z : Controlled A (U ⊔ V)) (b : Approximates A (U ⊓ V) V) :
    Function.Surjective (difference p U V) ∧ IsOpenMap (difference p U V) :=
  Frechet.open_of_dense (E := ↥(space p U) × ↥(space p V)) (F := ↥(space p (U ⊓ V)))
    ((frechet p U).prod (frechet p V)) (frechet p _) (difference p U V)
      (finite_difference p z) (b.dense_difference p)

/-- The finite interpolation data and the error on the old compact
    are controlled simultaneously by openness at zero. -/
theorem approximates_union (z : Controlled A (U ⊔ V))
    (b : Approximates A (U ⊓ V) V) : Approximates A U (U ⊔ V) := by
  refine ⟨le_sup_left,?_⟩
  intro u f K k i D d j o g r hr
  have j₀ : D ⊆ V := by
    intro x hx
    exact (show x ∈ U ∨ x ∈ V from j hx).resolve_left fun q => Set.disjoint_left.mp o q hx
  let a := realize p f
  obtain ⟨t,s,h⟩ := b.sequence p (restrict p (inf_le_left : U ⊓ V ≤ U) a)
    d j₀ (o.mono_left inter_subset_left) g (half_pos hr)
  have c := (splitting p z b).2.image_mem_nhds
    (prod_mem_nhds (near_zero p k i (half_pos hr)) (near_zero p d.isCompact j₀ (half_pos hr)))
  rw [show difference p U V (0,0) = 0 from map_zero _] at c
  obtain ⟨n,⟨y,w⟩,⟨v,e⟩,m⟩ := ((difference_tendsto p a s).eventually c).exists
  obtain ⟨u₁,l₁,l₂,l₃⟩ := glue (holomorphic p (a-y)) (holomorphic p (t n-w))
    (correct p m)
  refine ⟨u₁,l₁,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← l₂ (i hx),← realize_val p f (i hx),sub_error p _ _ (i hx)]
    exact (v x hx).trans (half_le_self hr.le)
  rw [← l₃ (j₀ hx)]
  exact norm_step ((sub_error p (t n) w (j₀ hx)).trans_le (e x hx)) (h n x hx)

end ANNS.ChapterIII.Bumping.Runge.Singular

