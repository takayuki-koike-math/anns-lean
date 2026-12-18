module

public import ANNS.ChapterIII.HolomorphicImage

/-! # ANNS III.2.64. Meromorphic units and local quotients with both factors regular -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

def atUnit (R : LocRingSpC) {U : Opens R.space} (p : U) : (M R U)ˣ →* (Q R p.val)ˣ :=
  Units.map (atPoint R p).toMonoidHom

def resUnit (i : V ≤ U) : (M R U)ˣ →* (M R V)ˣ :=
  Units.map (res i).toMonoidHom

theorem atUnit_res (i : V ≤ U) (f : (M R U)ˣ) (p : V) :
    atUnit R p (resUnit i f) = atUnit R (U := U) ⟨_,i p.property⟩ f := rfl

theorem unit_ext {f g : (M R U)ˣ} (he : ∀ p : U, atUnit R p f = atUnit R p g) :
    f = g := Units.ext (ext fun p ↦ congrArg Units.val (he p))

theorem regular_numerator {f : M R U} (hu : ∀ p : U, IsUnit (f.val p))
    {a b : Sections R.space V} (i : V ≤ U) (hb : Regular R b)
    (he : ∀ y : V, f.val ⟨_,i y.property⟩ * imageAt R y b = imageAt R y a) : Regular R a :=
  fun y ↦ (unit_numerator (he y) (hb y)).mp (hu _)

theorem unit_iff (f : M R U) : IsUnit f ↔ ∀ p : U, IsUnit (f.val p) := by
  refine ⟨fun hf p ↦ hf.map (atPoint R p),fun hu ↦ ?_⟩
  let g (p : U) := ((hu p).unit⁻¹).val
  have hh (p : U) : f.val p * g p = 1 := (hu p).unit.val_inv
  have hg : g ∈ ring R U := by
    intro p
    obtain ⟨V,hp,i,a,b,hb,he⟩ := local_rep f p
    refine ⟨V,hp,homOfLE i,b,a,regular_numerator hu i hb he,fun y ↦ ?_⟩
    change g ⟨_,i y.property⟩ * imageAt R y a = _
    rw [← he y,mul_comm, mul_assoc, mul_comm (imageAt _ _ _), ← mul_assoc,hh,one_mul]
  exact isUnit_iff_exists_inv.mpr ⟨⟨g,hg⟩,ext hh⟩

theorem local_unit (f : (M R U)ˣ) (p : U) :
    ∃ (V : Opens R.space) (_ : p.val ∈ V) (i : V ≤ U) (a b : Sections R.space V)
      (ha : Regular R a) (hb : Regular R b), ∀ y : V,
        atUnit R (U := U) ⟨_,i y.property⟩ f = fraction (ha y) (hb y) := by
  obtain ⟨V,hp,i,a,b,hb,he⟩ := local_rep f.val p
  have ha := regular_numerator ((unit_iff _).mp f.isUnit) i hb he
  exact ⟨V,hp,i,a,b,ha,hb,fun y ↦ (fraction_iff _ _).mpr (he y)⟩

theorem unit_incl (s : Sections R.space U) : IsUnit (incl R U s) ↔ Regular R s :=
  (unit_iff _).trans (forall_congr' fun _ ↦ invertible_iff)

def liftUnit {s : Sections R.space U} (hs : Regular R s) : (M R U)ˣ :=
  ((unit_incl s).mpr hs).unit

theorem at_lift {s : Sections R.space U} (hs : Regular R s) (p : U) :
    atUnit R p (liftUnit hs) = unitOf (hs p) := Units.ext rfl

theorem lift_cut {s : Sections R.space U} (hs : Regular R s) (i : V ≤ U) :
    resUnit i (liftUnit hs) = liftUnit (hs.cut_section i) := Units.ext (incl_cut i s)

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
