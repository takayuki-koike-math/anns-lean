module

public import ANNS.ChapterIII.ProjectionPartition

/-! # ANNS III.2.99. Slicing (172) on the regular part, independent of the smooth modification -/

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

def slicesOf (A : Set R.space) (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ) :=
  row (regularPart R A ∩ (a.coord q).source) (base L ∘ a.coord q) (ψ ∘ a.coord q)

variable {h a C K} {q : R.space} {L : H n →L[ℂ] H p} {ψ : H n → ℂ}

theorem IsIntegral.slices {T₀ : StrongDual ℂ (Test h a C K (p*2))}
    (ht : IsIntegral h a C K A p T₀) {f : Test h a C K (p*2)}
    (hf : Horizontal h a C K q L ψ f) : SumIntegral volume (slicesOf h a A q L ψ) (T₀ f) := by
  obtain ⟨s,b,_⟩ := ht.formula
  rw [ht.eq_current s b]
  apply reindex (s.slices h a b C K q L ψ hf) s.project
  · intro x hx y hy e
    exact congrArg Subtype.val (s.good_embedding.injective
      (show s.project (⟨x,hx.1⟩ : s.good).val = s.project (⟨y,hy.1⟩ : s.good).val from e))
  · exact fun _ hx ↦ ⟨s.good_iff.mp hx.1,hx.2⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  rintro z ⟨hz,hq⟩ _
  obtain ⟨y,hy,rfl⟩ := s.good_image.ge hz
  exact ⟨y,⟨hy,hq⟩,rfl⟩

def counted (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (D : Divisor R)
    (q : R.space) (L : H n →L[ℂ] H (n-1)) (ψ : H n → ℂ) (y : Model (n-1)) (x : R.space) :=
  ∑' P : Component R,(D.val P : ℂ) * slicesOf h a P.val q L ψ y x

theorem counted_single (D : Divisor R) (M : H n →L[ℂ] H (n-1)) (y : Model (n-1))
    (P : Component R) (hs : ∀ Q : Component R,x ∈ Q.val → D.val Q ≠ 0 → Q = P) :
    counted h a D q M ψ y x = (D.val P : ℂ) * slicesOf h a P.val q M ψ y x := by
  apply tsum_eq_single
  intro Q hq
  by_cases e : D.val Q = 0
  · simp [e]
  apply mul_eq_zero_of_right
  by_contra hn
  have hz := (row_mem hn).1.1
  have hm : x ∈ Q.val := by
    obtain ⟨z,_,rfl⟩ := hz
    exact (support_vanishing Q.property.1).le z.property
  exact hq (hs Q hm e)

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
