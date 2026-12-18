module

public import Oka.GlobalZerosImage
public import Oka.ConvexInterpolation

/-! The ideal of functions vanishing at all but finitely many of a prescribed family of points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {T : Type} {E : Set X}

def locus (I : Ideal A.Global) : Set X :=
  {p | ∀ g ∈ I, A.val g p = 0}

def pointIdeal (A : Functions X) (p : X) : Ideal A.Global :=
  RingHom.ker (A.ev (⟨p,trivial⟩ : (⊤ : Opens X)))

theorem in_locus (I : Ideal A.Global) (p : X) :
    p ∈ locus I ↔ I ≤ pointIdeal A p :=
  ⟨fun h g hg => h g hg,fun h _ hg => h hg⟩

def tailIdeal (A : Functions X) (r : T → X) : Ideal A.Global where
  carrier := {g | ∀ᶠ t in cofinite, A.val g (r t) = 0}
  zero_mem' := by
    change ∀ᶠ t in cofinite, A.val 0 (r t) = 0
    simp [Functions.val]
  add_mem' := by
    intro f g hf hg
    change ∀ᶠ t in cofinite, A.val f (r t) = 0 at hf
    change ∀ᶠ t in cofinite, A.val g (r t) = 0 at hg
    change ∀ᶠ t in cofinite, A.val (f + g) (r t) = 0
    filter_upwards [hf,hg] with t ef eg
    unfold Functions.val at *
    rw [map_add,ef,eg,add_zero]
  smul_mem' := by
    intro f g hg
    change ∀ᶠ t in cofinite, A.val g (r t) = 0 at hg
    change ∀ᶠ t in cofinite, A.val (f * g) (r t) = 0
    filter_upwards [hg] with t eg
    unfold Functions.val at *
    rw [map_mul,eg,mul_zero]

theorem tail_proper (A : Functions X) [Infinite T] (r : T → X) :
    tailIdeal A r ≠ ⊤ := by
  intro e
  have he : ∀ᶠ t in cofinite, A.val 1 (r t) = 0 :=
    (Ideal.eq_top_iff_one _).mp e
  obtain ⟨x,hx⟩ := he.exists
  simp [Functions.val] at hx

theorem tail_finite (A : Functions X) [Infinite T] (r : T → X) (h : (tailIdeal A r).FG) :
    (locus (tailIdeal A r)).Nonempty := by
  obtain ⟨n,s,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  change ideal s = tailIdeal A r at e
  have d (i) : ∀ᶠ t in cofinite, A.val (s i) (r t) = 0 :=
    (show s i ∈ tailIdeal A r from e.le (Ideal.subset_span (mem_range_self i)))
  obtain ⟨t,ht⟩ := (eventually_all.mpr d).exists
  refine ⟨r t,(in_locus _ _).mpr ?_⟩
  rw [← e]
  exact Ideal.span_le.mpr (range_subset_iff.mpr (fun i => ht i))
end Oka.Grauert.GlobalZeros
