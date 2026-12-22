module

public import ANNS.ChapterIII.BoundaryHullCore

public import ANNS.ChapterIII.BumpSiteRunge

/-! # ANNS III.2.181. Approximation on compacts in the actual topology of functions -/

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

theorem continuous_hol (h : Hol A U u) : Continuous (fun x : U => u x.val) := by
  obtain ⟨s,e⟩ := h
  exact (show (fun x : U => A.ev x s) = fun x => u x.val from funext e) ▸ A.cont s

def realize (h : Hol A U u) : space p U :=
  ⟨⟨fun x => u x.val,continuous_hol h⟩,h⟩

theorem realize_val (h : Hol A U u) (j : x ∈ U) : extend (realize p h).val x = u x :=
  dite_eq_left j

theorem holomorphic (f : space p U) : Hol A U (extend f.val) :=
  regular_iff.mp f.property

theorem extend_res (i : U ≤ V) (f : space p V) (j : x ∈ U) :
    extend (restrict p i f).val x = extend f.val x :=
  (extend_val _ (⟨x,j⟩ : U)).trans (extend_val f.val ⟨x,i j⟩).symm

theorem extend_sub (f g : space p U) (j : x ∈ U) :
    extend (f - g).val x = extend f.val x - extend g.val x := by
  rw [show extend _ x = (f-g).val ⟨x,j⟩ from extend_val (f-g).val ⟨x,j⟩,
    show extend _ x = f.val ⟨x,j⟩ from extend_val f.val ⟨x,j⟩,
    show extend _ x = g.val ⟨x,j⟩ from extend_val g.val ⟨x,j⟩]
  rfl

/-- Compact error bars as actual neighbourhoods in the function space. -/
theorem near_zero (k : IsCompact K) (m : K ⊆ U) (hr : 0 < r) :
    {s : space p U | ∀ x ∈ K, ‖extend s.val x‖ ≤ r} ∈ 𝓝 (0 : space p U) := by
  have t : Tendsto (fun f : space p U => f.val) (𝓝 (0 : space p U)) (𝓝 (0 : C(U,ℂ))) :=
    continuous_subtypeVal.tendsto (0 : space p U)
  have q := (Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t _
      (compact_preimage k m))) r hr
  filter_upwards [q] with f hf
  intro x hx
  have v := hf ⟨x,m hx⟩ hx
  rw [show extend _ x = f.val ⟨x,m hx⟩ from extend_val f.val ⟨x,m hx⟩]
  exact (show ‖f.val ⟨x,m hx⟩‖ < r by simpa only [ContinuousMap.zero_apply,dist_zero_left] using v).le

end ANNS.ChapterIII.Bumping.Runge
