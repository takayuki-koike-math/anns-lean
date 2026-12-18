module

public import ANNS.ChapterIII.HypersurfaceEquation
public import ANNS.ChapterIII.OrderProduct

/-! # ANNS III.2.62. Locally holomorphic germs up to units and the order along a hypersurface -/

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

/-- Local equations, taken up to a holomorphic unit at each point.
No global equation is required. We allow the zero germ. -/
structure Family (R : LocRingSpC) where
  germ : ∀ p : R.space, LocalRing R p
  local_eq : ∀ x : R.space, ∃ U : Opens R.space, x ∈ U ∧ ∃ f : Sections R.space U,
    ∀ p : U, Associated (germ p.val) (germAt R p.property f)

namespace Family

def ofSection (R : LocRingSpC) (f : Sections R.space ⊤) : Family R where
  germ x := germAt R (U := ⊤) (show x ∈ (⊤ : Opens R.space) from trivial) f
  local_eq _ := ⟨⊤,trivial,f,fun _ ↦ Associated.refl _⟩

def ofHypersurface (ha : Hypersurface R A) : Family R where
  germ x := (Branches.principal ha x).choose
  local_eq x := by
    obtain ⟨U,hx,t,ht,_⟩ := exists_generator ha x
    refine ⟨U,hx,t,fun y ↦ ?_⟩
    let := ((corollary_2_5 ha.1).2 y.val).2.1
    exact Ideal.span_singleton_eq_span_singleton.mp
      (((Branches.principal ha y.val).choose_spec.2).symm.trans (ht y))

def mul (F G : Family R) : Family R where
  germ x := F.germ x * G.germ x
  local_eq x := by
    obtain ⟨U,hu,f,hf⟩ := F.local_eq x
    obtain ⟨V,hv,g,hg⟩ := G.local_eq x
    refine ⟨U ⊓ V,⟨hu,hv⟩,cut inf_le_left f * cut inf_le_right g,fun p ↦ ?_⟩
    rw [map_mul,germ_cut,germ_cut]
    exact (hf ⟨_,p.property.1⟩).mul_mul (hg ⟨_,p.property.2⟩)

end Family

def exponent (A : Set R.space) (F : Family R) : ℕ∞ :=
  ⨅ x ∈ A, order ((vanishing R A).atPoint x) (F.germ x)

def AtLeast (A : Set R.space) (F : Family R) (k : ℕ) : Prop :=
  ∀ x ∈ A, F.germ x ∈ (vanishing R A).atPoint x ^ k

theorem le_exponent {F : Family R} : (k : ℕ∞) ≤ exponent A F ↔ AtLeast A F k := by
  simp only [exponent,le_iInf_iff,le_order,AtLeast]

def exceptional (A : Set R.space) (F : Family R) (k : ℕ) : Set R.space :=
  {x ∈ A | (vanishing R A).atPoint x ^ k ≠ Ideal.span {F.germ x}}

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
