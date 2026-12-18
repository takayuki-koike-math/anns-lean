module

public import ANNS.ChapterIII.CartierLocal

/-! # ANNS III.2.67. Cover presentations and equality after common refinement -/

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

def Compatible (f : (M R U)ˣ) (g : (M R V)ˣ) : Prop :=
  resUnit (inf_le_left : U ⊓ V ≤ U) f / resUnit inf_le_right g ∈ (holUnits R (U ⊓ V)).range

theorem compatible_iff {f : (M R U)ˣ} {g : (M R V)ˣ} :
    Compatible f g ↔ ∀ (x : R.space) (hx : x ∈ U) (hy : x ∈ V),
      classAt R (U := U) ⟨x,hx⟩ f = classAt R (U := V) ⟨x,hy⟩ g := by
  rw [Compatible,← principal_eq_iff,Subtype.ext_iff,funext_iff]
  exact ⟨fun he x hx hy ↦ he ⟨x,hx,hy⟩,fun he p ↦ he p.val p.property.1 p.property.2⟩

theorem Defines.compatible {D : Divisor R} {f : (M R U)ˣ} {g : (M R V)ˣ}
    (hf : Defines D f) (hg : Defines D g) : Compatible f g :=
  (hf.overlap hg inf_le_left inf_le_right).exists

variable {ι κ : Type} {O : ι → Opens R.space} {N : κ → Opens R.space}

theorem glue {f : ∀ i, (M R (O i))ˣ} (hc : ∀ x : R.space, ∃ i, x ∈ O i)
    (he : ∀ i j, Compatible (f i) (f j)) :
    ∃! D : Divisor R, ∀ i, Defines D (f i) := by
  choose j hj using hc
  let g (x : R.space) := classAt R (U := O (j x)) ⟨x,hj x⟩ (f (j x))
  have hh (i : ι) (p : O i) : classAt R p (f i) = g p.val :=
    compatible_iff.mp (he i (j p.val)) p.val p.property (hj p.val)
  let D : Divisor R := ⟨fun p ↦ g p.val,fun p ↦
    ⟨O (j p.val),hj p.val,homOfLE le_top,f (j p.val),hh _⟩⟩
  exact ⟨D,fun i ↦ defines_iff.mpr (hh i),fun E hE ↦ ext fun x ↦
    (defines_iff.mp (hE (j x)) ⟨x,hj x⟩).symm⟩

theorem definition_2_67 {D E : Divisor R} {f : ∀ i, (M R (O i))ˣ} {g : ∀ j, (M R (N j))ˣ}
    (hc : ∀ x : R.space, ∃ i, x ∈ O i) (hd : ∀ x : R.space, ∃ j, x ∈ N j)
    (hf : ∀ i, Defines D (f i)) (hg : ∀ j, Defines E (g j)) :
    D = E ↔ ∀ i j, Compatible (f i) (g j) := by
  constructor
  · rintro rfl
    exact fun i j ↦ (hf i).compatible (hg j)
  intro he
  apply ext
  intro x
  obtain ⟨i,hi⟩ := hc x
  obtain ⟨j,hj⟩ := hd x
  exact (defines_iff.mp (hf i) ⟨x,hi⟩).symm.trans
    ((compatible_iff.mp (he i j) x hi hj).trans (defines_iff.mp (hg j) ⟨x,hj⟩))

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
