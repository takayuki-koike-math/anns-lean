module

public import ANNS.ChapterIII.IntersectionPrime

/-! # ANNS III.2.144. Transversality descends to the active prime divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

def absolute (D : Weil.Divisor R) : Weil.Divisor R :=
  ⟨fun P => |D.val P|,by
    intro x
    obtain ⟨U,hu,hf⟩ := D.property x
    exact ⟨U,hu,hf.subset fun P hp => ⟨abs_ne_zero.mp hp.1,hp.2⟩⟩⟩

theorem absolute_effective (D : Weil.Divisor R) : Effective (absolute D) :=
  fun _ => abs_nonneg _

theorem absolute_support (D : Weil.Divisor R) :
    Weil.support (absolute D) = Weil.support D := by
  ext x
  exact ⟨fun ⟨P,hp,hx⟩ => ⟨P,abs_ne_zero.mp hp,hx⟩,
         fun ⟨P,hp,hx⟩ => ⟨P,abs_ne_zero.mpr hp,hx⟩⟩

theorem any_hypersurface (h : IsComplexManifold R) (D : Weil.Divisor R) :
    Codimension.Hypersurface R (Weil.support D) := by
  rw [← absolute_support D]
  exact Crossings.support_hypersurface h (absolute_effective D)

theorem Transverse.restrict_left (h : IsComplexManifold R) (D : Weil.Divisor R)
    {P : Component R} (hp : D.val P ≠ 0) (t : Transverse R (Weil.support D) Z) :
    Transverse R P.val Z := by
  intro x hx
  obtain ⟨ha,hb,hs⟩ := t x ⟨⟨P,hp,hx.1⟩,hx.2⟩
  have hl : P.val ⊆ Weil.support D := fun _ hy => ⟨P,hp,hy⟩
  rw [smooth_ideal (any_hypersurface h D) ha hl hx.1] at hs
  exact ⟨smooth_prime (any_hypersurface h D) ha hl hx.1,hb,hs⟩

theorem Transverse.primes (h : IsComplexManifold R) {D E : Weil.Divisor R}
    (t : Transverse R (Weil.support D) (Weil.support E))
    {P Q : Component R} (hp : D.val P ≠ 0) (hq : E.val Q ≠ 0) :
    Transverse R P.val Q.val :=
  ((t.restrict_left h D hp).symm.restrict_left h E hq).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection