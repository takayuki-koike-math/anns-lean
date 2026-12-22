module

public import ANNS.ChapterIII.ReflectedHarmonic

/-! # ANNS III.2.127. Dimension bounds and reflection across the middle row of the diamond -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

open Dolbeault

variable [T2Space X] [CompactSpace X]
local notation "u₁" => IsUnitaryFlat.trivial A 1

theorem number_le (hg : g.Kahler) (p q : ℕ) :
    number A p q ≤ number A (n-q) (n-p) := by
  let u := u₁
  let := finite_harmonic g u.metric (n-q) (n-p)
  unfold number
  rw [← (harmonicIso g u.metric p q).finrank_eq,
    ← (harmonicIso g u.metric (n-q) (n-p)).finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective (reflected_injective g u hg p q)

theorem number_reflection (hg : g.Kahler) (hp : p ≤ n) (hq : q ≤ n) :
    number A p q = number A (n-q) (n-p) := by
  refine Nat.le_antisymm (number_le g hg p q) ?_
  simpa only [Nat.sub_sub_self hp,Nat.sub_sub_self hq] using number_le g hg (n-q) (n-p)

include g in
theorem number_zero (he : n < p ∨ n < q) : number A p q = 0 := by
  let P := ProductBundle.bundle A 1
  let h := (u₁).metric
  unfold number
  rw [← (harmonicIso g h p q).finrank_eq]
  have hv (v : harmonic g h p q) : v = 0 := by
    apply Subtype.ext
    apply P.asMixed_injective ⊤ p q
    exact degree_vanish b (v := P.asMixed ⊤ p q v.val) v.val.property.2 he
  let : Subsingleton (harmonic g h p q) := ⟨fun v w ↦ (hv v).trans (hv w).symm⟩
  exact Module.finrank_zero_of_subsingleton

variable [PathConnectedSpace X]

theorem number_origin (hg : g.Kahler) : number A 0 0 = 1 := by
  have h₀ := singular_hodge_sum g hg 0
  rw [Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at h₀
  exact h₀.symm.trans ((singularCohomologyZeroComplexEquiv X ℂ).finrank_eq.trans
    (Module.finrank_self ℂ))

theorem number_top (hg : g.Kahler) : number A n n = 1 := by
  rw [number_reflection g hg (le_refl _) (le_refl _),Nat.sub_self]
  exact number_origin g hg

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
