module

public import Oka.AnalyticSpaceClosedRadical

/-! Local containment of closed analytic germs is equivalent to containment of a power of the defining ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

theorem along_anti (h : ∀ᶠ z in 𝓝 x, z ∈ Q.locus → z ∈ P.locus) :
    P.reduced.ideal x ≤ Q.reduced.ideal x := by
  change IdealFamily.radical X.T P.ideal x ≤ IdealFamily.radical X.T Q.ideal x
  rw [P.finite.radical_eq X.T X.atlas,Q.finite.radical_eq X.T X.atlas]
  rintro t ⟨V,hx,s,a,rfl⟩
  apply (Components.along_iff X.T hx s).mpr
  filter_upwards [h] with z b hz u using a ⟨z,hz⟩ (b u)

theorem along_iff : (∀ᶠ z in 𝓝 x, z ∈ Q.locus → z ∈ P.locus) ↔
    P.ideal x ≤ (Q.ideal x).radical := by
  refine ⟨fun h => (P.le_reduced x).trans (along_anti h),fun e => ?_⟩
  obtain ⟨V,hx,I,fi,s,b⟩ := P.finite x
  have l (i : I) : germ X.R hx (s i) ∈ Components.along X.T Q.locus x := by
    change germ X.R hx (s i) ∈ Components.along X.T (IdealFamily.zeros Q.ideal) x
    rw [← Q.finite.radical_eq X.T X.atlas]
    exact e (b.mem hx i)
  filter_upwards [V.isOpen.eventually_mem hx,
    eventually_all.mpr fun i => (Components.along_iff X.T hx (s i)).mp (l i)] with y hy t w
  exact (b.zeros_iff X.T X.atlas y hy).mpr (fun i => t i hy w)

theorem exponent_iff : (∀ᶠ z in 𝓝 x, z ∈ Q.locus → z ∈ P.locus) ↔
    ∃ k : ℕ, P.ideal x ^ (k+1) ≤ Q.ideal x := by
  rw [along_iff]
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨n,w⟩ := ClosedQuotient.exponent_near X.T Q.ideal X.atlas P.finite Q.finite h
    exact ⟨n,(Ideal.pow_le_pow_right (Nat.le_succ n)).trans w.self_of_nhds⟩
  rintro ⟨k,h⟩ a ha
  exact ⟨k+1,h (Ideal.pow_mem_pow ha _)⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
