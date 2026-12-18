module

public import ANNS.ChapterIII.MonomialIdeal

/-! # ANNS III.2.71. From principalization with normal crossings to (168), with uniqueness and the precise support. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open LocalEquation Fractions Twist Along
open scoped nonZeroDivisors

open Crossings

/-- Right-hand side of (168), as an equality of ideal sheaves. -/
def DefinesIdeal (I : DefiningIdeal R) (D : Cartier.Divisor R) : Prop :=
  ∃ hD : Effective D, I = ideal hD

theorem DefinesIdeal.invertible {D : Cartier.Divisor R} (hd : DefinesIdeal I D) :
    Modules.Invertible I.asModule := by
  obtain ⟨hD,rfl⟩ := hd
  exact ideal_rank _

theorem DefinesIdeal.support {D : Cartier.Divisor R} (hd : DefinesIdeal I D)
    (h : IsComplexManifold R) : I.support = Weil.support (toWeil h D) := by
  obtain ⟨hD,rfl⟩ := hd
  exact support_weil h hD

theorem DefinesIdeal.unique {D F : Cartier.Divisor R} (hd : DefinesIdeal I D)
    (hf : DefinesIdeal I F) : D = F := by
  obtain ⟨hD,rfl⟩ := hd
  obtain ⟨hF,e⟩ := hf
  exact unique_cartier hD hF e

structure Principalized (I : DefiningIdeal R) (φ : T ⟶ R) : Prop where
  invertible : Modules.Invertible (extendIdeal φ I).asModule
  normal : Simple T (φ.val.base ⁻¹' I.support)

theorem principalized_iff (g : IsComplexManifold T) :
    Principalized I φ ↔ ∃! D : Cartier.Divisor T, DefinesIdeal (extendIdeal φ I) D ∧
      HasSNC (toWeil g D) := by
  constructor
  · intro h
    obtain ⟨D,hd,_⟩ := invertible_iff_cartier.mp h.invertible
    have hs : DefinesIdeal (extendIdeal φ I) D := hd
    have he := hs.support g
    rw [extend_support] at he
    exact ⟨D,⟨hs,(effective_compare g D).mp hd.choose,he ▸ h.normal⟩,fun _ hE ↦
      hE.1.unique hs⟩
  intro h
  obtain ⟨D,hd,hs⟩ := h.exists
  exact ⟨hd.invertible,by rw [← extend_support,hd.support g]; exact hs.2⟩

theorem Principalized.monomial (a : Principalized I φ) {p : T.space}
    (hp : φ.val.base p ∈ I.support) : Monomial (extendIdeal φ I) p :=
  monomial_at a.invertible (by rw [extend_support]; exact a.normal.1)
    (by rw [extend_support]; exact hp)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
