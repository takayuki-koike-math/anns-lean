module

public import ANNS.ChapterIII.SectionOrder
public import ANNS.ChapterIII.SmoothEquation
public import ANNS.ChapterIII.OrderUnits

/-! # ANNS III.2.62. Point order and the order on transverse discs away from a proper analytic set -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open scoped Weierstrass

theorem general_factor (ha : Hypersurface R A)
    (hx : x ∈ A \ exceptional A F k)
    {a : LocalRing R x} (ht : (vanishing R A).atPoint x = Ideal.span {a}) :
    Associated (F.germ x) (a ^ k) := by
  let := ((corollary_2_5 ha.1).2 x).2.1
  have hh : (vanishing R A).atPoint x ^ k = Ideal.span {F.germ x} :=
    by_contra fun hn ↦ hx.2 ⟨hx.1,hn⟩
  rw [ht,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at hh
  exact hh.symm

theorem general_point (ha : Hypersurface R A) (he : exponent A F = k) (hx : x ∈ A \ exceptional A F k)
    (hr : x ∈ Reduction.regularPart R A) :
    pointOrder (F.germ x) = exponent A F := by
  obtain ⟨a,_,ht⟩ := Branches.principal ha x
  rw [pointOrder_associated (general_factor ha hx ht),pointOrder_pow ha.1,
    smooth_order ha hr ht,nsmul_one,he]

theorem transverse (ha : Hypersurface R A) (he : exponent A F = k) (hx : x ∈ A \ exceptional A F k)
    {a : LocalRing R x} (ht : (vanishing R A).atPoint x = Ideal.span {a})
    (d : LocalRing R x →+* Oka.HolGerm ℂ) (hd : pointOrder (d a) = 1)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : d (F.germ x) = Oka.HolGerm.ofFun f hf) :
    analyticOrderAt f 0 = exponent A F := by
  rw [← one_variable hf,← hg,disc_test d (general_factor ha hx ht) hd,he]

theorem proper_exceptional (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (he : exponent A F = k) :
    AnalyticSubset R (exceptional A F k) ∧ exceptional A F k ⊂ A ∧
      closure (A \ exceptional A F k) = A := by
  have h := le_exponent.mp he.ge
  exact ⟨exceptional_analytic ha h,⟨fun _ hx ↦ hx.1,fun hs ↦
    lt_irrefl _ ((next_iff.mp (le_exponent.mpr ((h.next ha).mpr hs))).trans_eq he)⟩,
    exceptional_dense ha hi he⟩

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
