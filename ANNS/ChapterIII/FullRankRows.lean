module

public import ANNS.ChapterIII.RowPositiveCurrent

/-! # ANNS III.2.103. Every nonzero constant test of codimension one comes from a complex line splitting -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}

open Bidegree ExteriorAlgebra Matrix

theorem exists_split_base (hn : 0 < n) (L : H n →ₗ[ℂ] H (n-1)) (hL : Function.Surjective L) :
    ∃ β : H n ≃L[ℂ] ℂ × H (n-1),(proj β).toLinearMap = L := by
  have hh := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL,finrank_top] at hh
  have hk : Module.finrank ℂ (LinearMap.ker L) = Module.finrank ℂ ℂ := by
    simp only [H,Module.finrank_pi,Fintype.card_fin,Module.finrank_self] at hh ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  have hi : Function.Injective (g.prod L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hv : x ∈ LinearMap.ker L := congrArg Prod.snd hx
    have he : g x = e ⟨x,hv⟩ := DFunLike.congr_fun hg ⟨x,hv⟩
    exact congrArg Subtype.val (e.injective
      (he.symm.trans ((show g x = 0 from congrArg Prod.fst hx).trans (map_zero e).symm)))
  have hr : Module.finrank ℂ (H n) = Module.finrank ℂ (ℂ × H (n-1)) := by
    rw [Module.finrank_prod,Module.finrank_self]
    simp only [H,Module.finrank_pi,Fintype.card_fin]
    omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hr).toContinuousLinearEquiv,rfl⟩

theorem row_or_zero (hn : 0 < n) (M : Matrix (Fin (n-1)) (Fin n) ℂ) :
    Bidegree.test M = 0 ∨ ∃ β : H n ≃L[ℂ] ℂ × H (n-1),projRows β = M := by
  by_cases hi : LinearIndependent ℂ M.row
  · obtain ⟨β,hβ⟩ := exists_split_base hn (Matrix.toLin' M) hi.mulVec_surjective
    exact Or.inr ⟨β,by rw [projRows,hβ,LinearMap.toMatrix'_toLin']⟩
  have he : word .hol M.row = 0 :=
    ((ιMulti ℂ (n-1)).compLinearMap (letter .hol)).map_linearDependent _ hi
  exact Or.inl (by simp [Bidegree.test,Bidegree.pair,he])

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
