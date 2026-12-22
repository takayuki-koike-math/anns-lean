module

public import ANNS.ChapterIII.BumpDensity

/-! # ANNS III.2.181. Small corrections on a bump from open mapping -/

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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable (p : Atlas A)
variable [T2Space X]

/-- All sufficiently small errors can be corrected on both sides.
    Compact sets and precision can be prescribed independently. -/
theorem small_splittings (l : Coordinates A) (z : Controlled A (U ⊔ V))
    (b : Approximates A (U ⊓ V) V) (k : IsCompact K) (i : K ⊆ U)
    (m : IsCompact L) (j : L ⊆ V) (hr : 0 < r) :
    ∀ᶠ e in 𝓝 (0 : space p (U ⊓ V)), ∃ (f : space p U) (g : space p V),
      difference p U V (f,g) = e ∧ (∀ x ∈ K, ‖extend f.val x‖ ≤ r) ∧
        ∀ x ∈ L, ‖extend g.val x‖ ≤ r := by
  have q := (splitting p l z (b.dense_difference p)).2
  have t := prod_mem_nhds (near_zero p k i hr) (near_zero p m j hr)
  have w := q.image_mem_nhds t
  rw [show difference p U V (0,0) = 0 from map_zero _] at w
  filter_upwards [w] with e h
  obtain ⟨⟨f,g⟩,⟨a,c⟩,s⟩ := h
  exact ⟨f,g,s,a,c⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem difference_tendsto (f : space p U) {t : ℕ → space p V}
    (s : Tendsto (fun n => restrict p (inf_le_right : U ⊓ V ≤ V) (t n)) atTop
      (𝓝 (restrict p (inf_le_left : U ⊓ V ≤ U) f))) :
    Tendsto (fun n => difference p U V (f,t n)) atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  let g := (restrict p (inf_le_left : U ⊓ V ≤ U) f).val
  have u := (tendsto_const_nhds (x := g)).sub (tendsto_subtype_rng.mp s)
  rw [show g - (restrict p (inf_le_left : U ⊓ V ≤ U) f).val = 0 from sub_self g] at u
  exact u

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem correct {g f : space p U} {s t : space p V}
    (m : difference p U V (g,s) = difference p U V (f,t)) :
    ∀ x ∈ (U ⊓ V : Opens X), extend (f-g).val x = extend (t-s).val x := by
  intro x hx
  have e := congrArg (fun a : space p (U ⊓ V) => a.val ⟨x,hx⟩) m
  change g.val ⟨x,hx.1⟩ - s.val ⟨x,hx.2⟩ = f.val ⟨x,hx.1⟩ - t.val ⟨x,hx.2⟩ at e
  rw [show extend _ x = (f-g).val ⟨x,hx.1⟩ from extend_val (f-g).val ⟨x,hx.1⟩,
    show extend _ x = (t-s).val ⟨x,hx.2⟩ from extend_val (t-s).val ⟨x,hx.2⟩]
  change f.val ⟨x,hx.1⟩ - g.val ⟨x,hx.1⟩ = t.val ⟨x,hx.2⟩ - s.val ⟨x,hx.2⟩
  rw [show f.val ⟨x,hx.1⟩ = g.val ⟨x,hx.1⟩ - s.val ⟨x,hx.2⟩ + t.val ⟨x,hx.2⟩ from
    (sub_eq_iff_eq_add.mp e.symm)]
  abel

end ANNS.ChapterIII.Bumping.Runge

