module

public import ANNS.ChapterIII.CartierUnderProducts

/-! # ANNS III.2.70. Pullbacks along maps preserving non-zero-divisors and composition -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

variable {S A' : Type} [CommRing S] [CommRing A'] {φ : S →+* A'}
    {q r : Class S} {v w : Class A'} {a b : S}

def Preserves (φ : S →+* A') : Prop := ∀ ⦃z : S⦄, z ∈ S⁰ → φ z ∈ A'⁰

theorem Preserves.of_injective [Nontrivial S] [IsDomain A'] (hf : Function.Injective φ) :
    Preserves φ :=
  fun _ ha ↦ mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff φ hf).mpr
    (nonZeroDivisors.ne_zero ha))

theorem present_class (q : Class S) :
    ∃ (a b : S) (ha : a ∈ S⁰) (hb : b ∈ S⁰), positive ha / positive hb = q := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (unitMap S).range q
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj S⁰ u.val
  have ha := (unit_numerator he b.property).mp u.isUnit
  refine ⟨a,b,ha,b.property,?_⟩
  rw [← fraction_class,← (fraction_iff _ _).mpr he]

theorem Preserves.carries (h : Preserves φ) (q : Class S) : ∃ w, Carries φ q w := by
  obtain ⟨a,b,ha,hb,he⟩ := present_class q
  exact ⟨_,a,b,ha,hb,h ha,h hb,he,rfl⟩

variable {B' : Type} [CommRing B'] {ψ : A' →+* B'} {u : Class B'}

theorem Preserves.comp (h : Preserves ψ) (k : Preserves φ) : Preserves (ψ.comp φ) :=
  fun _ hx ↦ h (k hx)

theorem Carries.comp (k : Carries ψ v u) (h : Carries φ q v) (hψ : Preserves ψ) :
    Carries (ψ.comp φ) q u := by
  obtain ⟨a,b,ha,hb,i,j,hq,rfl⟩ := h
  exact ⟨a,b,ha,hb,hψ i,hψ j,hq,
    ((Carries.of_positive i (hψ i)).div (Carries.of_positive j (hψ j))).unique k⟩

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
