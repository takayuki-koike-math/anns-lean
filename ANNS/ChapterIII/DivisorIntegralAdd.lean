module

public import ANNS.ChapterIII.WeilIntegration

/-! # ANNS III.2.98. Linearity without resolving inactive components -/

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

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

variable {h a C K} {D : Divisor R} {F : Family h a C K ((n-1)*2)}

open scoped ComplexOrder

variable {E : Divisor R} {T₀ U₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem Active.common {G : Family h a C K ((n-1)*2)} (hf : Active D F) (hg : Active E G) :
    ∃ L : Family h a C K ((n-1)*2),Active D L ∧ Active E L ∧ Active (D + E) L := by
  let L : Family h a C K ((n-1)*2) :=
    ⟨fun P ↦ if D.val P = 0 then G.term P else F.term P,by
      intro P
      split
      · exact G.support P
      · exact F.support P⟩
  have he (P : Component R) : IsIntegral h a C K P.val (n-1) (L.term P) ∨
      D.val P = 0 ∧ E.val P = 0 ∧ L.term P = 0 := by
    by_cases hp : D.val P = 0
    · simpa only [L,hp,ite_true,true_and] using hg P
    · exact Or.inl (by simpa only [L,ite_eq_right hp] using hf.integral P hp)
  refine ⟨L,fun P ↦ (he P).imp_right (fun e ↦ ⟨e.1,e.2.2⟩),
    fun P ↦ (he P).imp_right And.right,fun P ↦ (he P).imp_right ?_⟩
  rintro ⟨hd,hg,hz⟩
  exact ⟨show D.val P + E.val P = 0 by rw [hd,hg,add_zero],hz⟩

theorem IsDivisorIntegral.add (ht : IsDivisorIntegral h a C K D T₀)
    (hu : IsDivisorIntegral h a C K E U₀) :
    IsDivisorIntegral h a C K (D + E) (T₀ + U₀) := by
  obtain ⟨F,hf,rfl⟩ := ht
  obtain ⟨G,hg,rfl⟩ := hu
  obtain ⟨L,hd,he,hl⟩ := hf.common hg
  exact ⟨L,hl,by rw [L.add,hf.unique hd,hg.unique he]⟩

theorem IsDivisorIntegral.zsmul (ht : IsDivisorIntegral h a C K D T₀) (r : ℤ) :
    IsDivisorIntegral h a C K (r • D) (r • T₀) := by
  obtain ⟨F,hf,rfl⟩ := ht
  refine ⟨F,fun P ↦ (hf P).imp_right ?_,map_zsmul F.hom r D⟩
  rintro ⟨hz,he⟩
  exact ⟨show r • D.val P = 0 by rw [hz,smul_zero],he⟩

theorem zero (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) :
    IsDivisorIntegral h a C K 0 0 :=
  ⟨⟨fun _ ↦ 0,fun _ _ _ ↦ rfl⟩,fun _ ↦ Or.inr ⟨rfl,rfl⟩,Family.total_zero _⟩

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
