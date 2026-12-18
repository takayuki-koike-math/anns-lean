module

public import ANNS.ChapterIII.ModificationPull
public import ANNS.ChapterIII.OpenCartierChange
public import ANNS.ChapterIII.RestrictPrincipal
public import ANNS.ChapterIII.EffectiveIdealPull

/-! # ANNS III.2.70. Total transform of any Weil divisor by a full Cartier pullback between manifolds. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

def transform (h : IsComplexManifold R) (k : IsComplexManifold T) (u : Full φ) :
    Weil.Divisor R →+ Weil.Divisor T where
  toFun L := toWeil k (total (example_2_31_i h) (example_2_31_i k) u (ofWeil h L))
  map_zero' := by
    have he : ofWeil h 0 = 1 := toWeil_injective h (by rw [toWeil_ofWeil,toWeil_one])
    rw [he,map_one,toWeil_one]
  map_add' L M := by
    have he : ofWeil h (L + M) = ofWeil h L * ofWeil h M := by
      apply toWeil_injective h;rw [toWeil_mul,toWeil_ofWeil,toWeil_ofWeil,toWeil_ofWeil]
    rw [he,map_mul,toWeil_mul]

theorem transform_cartier (h : IsComplexManifold R) (k : IsComplexManifold T)
    (u : Full φ) (D : Cartier.Divisor R) :
    transform h k u (toWeil h D) =
      toWeil k (total (example_2_31_i h) (example_2_31_i k) u D) := by
  change toWeil k (total _ _ u (ofWeil h _)) = _
  rw [ofWeil_toWeil]

theorem transform_comp (h : IsComplexManifold R) (k : IsComplexManifold T)
    (l : IsComplexManifold S) (u : Full φ) (v : Full ψ) (L : Weil.Divisor R) :
    transform h l (v.comp u) L = transform k l v (transform h k u L) := by
  obtain ⟨D,rfl⟩ : ∃ D, toWeil h D = L := ⟨_,toWeil_ofWeil h L⟩
  rw [transform_cartier,transform_cartier,transform_cartier,
    total_comp _ (example_2_31_i k) _ u v]
  rfl

theorem transform_effective (h : IsComplexManifold R) (k : IsComplexManifold T)
    (u : Full φ) {L : Weil.Divisor R} (he : Weil.Effective L) :
    Weil.Effective (transform h k u L) :=
  (effective_compare k _).mp ((isTotal (example_2_31_i h) (example_2_31_i k) u _).effective
    ((effective_compare h (ofWeil h L)).mpr (by rwa [toWeil_ofWeil])))

theorem support_ideal (h : IsComplexManifold R) {D : Cartier.Divisor R}
    (hd : Effective D) : Weil.support (toWeil h D) = (Twist.ideal hd).support := by
  rw [← Twist.zero_weil h hd,Principal.support,Twist.ideal_support]

theorem transform_support (h : IsComplexManifold R) (k : IsComplexManifold T)
    (u : Full φ) {L : Weil.Divisor R} (he : Weil.Effective L) :
    Weil.support (transform h k u L) = φ.val.base ⁻¹' Weil.support L := by
  obtain ⟨D,rfl⟩ : ∃ D, toWeil h D = L := ⟨_,toWeil_ofWeil h L⟩
  have hd := (effective_compare h D).mpr he
  have hu := isTotal (example_2_31_i h) (example_2_31_i k) u D
  rw [transform_cartier,support_ideal k (hu.effective hd),support_ideal h hd,hu.support hd]

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
