module

public import ANNS.ChapterIII.LocalNullstellensatz
public import ANNS.ChapterIII.VanishingCongruence

/-! # ANNS III.2.37. Formula (157) for the zero germ of actual local sections on any complex space -/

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

def generatedAt (s : Fin m → Sections R.space U) (hx : x ∈ U) : Ideal (LocalRing R x) :=
  Ideal.span (Set.range fun i ↦ germAt R hx (s i))

def shrinkTuple (j : V ≤ U) (s : Fin m → Sections R.space U) : Fin m → Sections R.space V :=
  fun i ↦ R.space.presheaf.map (homOfLE j).op (s i)

theorem generatedAt_shrink (j : V ≤ U) (s : Fin m → Sections R.space U) (hv : x ∈ V) :
    generatedAt (R := R) (shrinkTuple j s) hv = generatedAt (R := R) s (j hv) := by
  simp only [generatedAt,shrinkTuple,germAt_res]

theorem zeroSet_shrink (j : V ≤ U) (s : Fin m → Sections R.space U) :
    ZeroSet (R := R) (shrinkTuple j s) = ZeroSet (R := R) s ∩ (V : Set R.space) := by
  ext y
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨⟨j hv,fun i ↦ (value_res j (s i) ⟨y,hv⟩).symm.trans (h i)⟩,hv⟩
  rintro ⟨⟨_,h⟩,hv⟩
  exact ⟨hv,fun i ↦ (value_res j (s i) ⟨y,hv⟩).trans (h i)⟩

theorem formula_157 (hR : IsComplexSpace R) (s : Fin m → Sections R.space U) (hx : x ∈ U) :
    (vanishing R (ZeroSet (R := R) s)).atPoint x = (generatedAt (R := R) s hx).radical := by
  apply le_antisymm
  · intro z hz
    obtain ⟨V,hv,t,rfl⟩ := R.space.presheaf.exists_germ_eq z
    let W := U ⊓ V
    have i : W ≤ U := inf_le_left
    have j : W ≤ V := inf_le_right
    have hw : x ∈ W := ⟨hx,hv⟩
    rw [← generatedAt_shrink i s hw]
    have e : ZeroSet (R := R) (shrinkTuple i s) =ᶠ[𝓝 x] ZeroSet (R := R) s := by
      rw [zeroSet_shrink]
      filter_upwards [W.isOpen.mem_nhds hw] with y hy
      exact and_iff_left hy
    rw [← vanishing_congr e] at hz
    have ht := germAt_res (R := R) j hw t
    change germAt R hv t ∈ _
    rw [← ht]
    apply germ_radical hR
    rw [ht]
    exact hz
  exact fun _ hz ↦ vanishing_radical _ _ _ (Ideal.radical_mono (vanish_equations s hx) hz)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
