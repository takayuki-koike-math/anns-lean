module

public import ANNS.ChapterIII.ScalarProbe

/-! # ANNS III.2.107. Smooth chart coefficients extended by zero on the model space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

def clip (a : P.Inside ⊤) (f : H a.val.dim → ℂ) : H a.val.dim → ℂ :=
  (a.val.domain : Set _).indicator f

theorem clip_in (f : H a.val.dim → ℂ) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    clip a f z = f z := indicator_of_mem hz f

theorem clip_out (f : H a.val.dim → ℂ) {z : H a.val.dim} (hz : z ∉ a.val.domain) :
    clip a f z = 0 := indicator_of_notMem hz f

theorem image_sub (ha : K ⊆ a.val.base) : a.val.e '' K ⊆ a.val.domain := by
  rintro _ ⟨x,hx,rfl⟩
  exact a.val.to_domain (ha hx)

theorem image_compact (hk : IsCompact K) (ha : K ⊆ a.val.base) : IsCompact (a.val.e '' K) :=
  hk.image_of_continuousOn (a.val.e.continuousOn.mono fun _ hx ↦ a.val.source (ha hx))

structure ChartFunction (a : P.Inside ⊤) (K : Set X) (f : H a.val.dim → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ f a.val.domain
  vanish : ∀ z ∈ a.val.domain, a.val.e.symm z ∉ K → f z = 0

variable {f : H a.val.dim → ℂ} (hf : ChartFunction a K f)
    (hk : IsCompact K) (ha : K ⊆ a.val.base)

namespace ChartFunction

include hf in
theorem zero_out {z : H a.val.dim} (hz : z ∉ a.val.e '' K) : clip a f z = 0 := by
  by_cases hr : z ∈ a.val.domain
  · exact (clip_in f hr).trans (hf.vanish z hr fun h ↦ hz ⟨_,h,a.val.e.right_inv hr.1⟩)
  exact clip_out f hr

include hf hk ha in
theorem compact : HasCompactSupport (clip a f) :=
  HasCompactSupport.intro (image_compact hk ha) fun _ ht ↦ hf.zero_out ht

include hf hk ha in
theorem contDiff : ContDiff ℝ ∞ (clip a f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hr : z ∈ a.val.domain
  · refine (hf.smooth.contDiffAt (a.val.domain.isOpen.mem_nhds hr)).congr_of_eventuallyEq ?_
    filter_upwards [a.val.domain.isOpen.eventually_mem hr] with t ht
    exact clip_in f ht
  have hn : z ∈ (a.val.e '' K)ᶜ := fun h ↦ hr (image_sub ha h)
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(image_compact hk ha).isClosed.isOpen_compl.eventually_mem hn] with t ht
  exact hf.zero_out ht

def toFactor (hf : ChartFunction a K f) (hk : IsCompact K) (ha : K ⊆ a.val.base) :
    Factor (H a.val.dim) :=
  ⟨clip a f,(hf.contDiff hk ha).of_le (by simp),hf.compact hk ha⟩

end ChartFunction

abbrev L (m : ℕ) := Lp ℂ 2 (MeasureTheory.volume (α := H m))

variable {m : ℕ}

def asLp (F : Factor (H m)) : L m :=
  (F.smooth.continuous.memLp_of_hasCompactSupport F.compact).toLp _

theorem asLp_ae (F : Factor (H m)) :
    asLp F =ᵐ[MeasureTheory.volume] F.val :=
  (F.smooth.continuous.memLp_of_hasCompactSupport F.compact).coeFn_toLp

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
