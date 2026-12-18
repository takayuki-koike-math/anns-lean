module

public import ANNS.ChapterIII.GermOrder
public import ANNS.ChapterIII.SpaceAnalyticSet

/-! # ANNS III.2.39. Order isomorphism between analytic germs and the order dual of radical ideals -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

abbrev Subgerm (R : LocRingSpC) (x : R.space) := {Z : SetGerm R x // Analytic R x Z}
abbrev Radical (R : LocRingSpC) (x : R.space) := {I : Ideal (LocalRing R x) // I.IsRadical}

theorem reverse (h : IsComplexSpace R) (hQ : Analytic R x Q) :
    P ≤ Q ↔ germIdeal R x Q ≤ germIdeal R x P := by
  exact ⟨fun e ↦ germ_antitone _ e,fun e ↦
    ((le_zero h P _).mpr e).trans_eq (zero_germ_inverse h hQ)⟩

def duality (h : IsComplexSpace R) (x : R.space) :
    Subgerm R x ≃o (Radical R x)ᵒᵈ where
  toFun P := OrderDual.toDual ⟨germIdeal R x P.val,germ_radical _⟩
  invFun I := ⟨zeroGerm h (OrderDual.ofDual I).val,zero_analytic _ _⟩
  left_inv P := Subtype.ext (zero_germ_inverse h P.property)
  right_inv I := congrArg OrderDual.toDual (Subtype.ext
    ((theorem_2_37 h (OrderDual.ofDual I).val).trans (OrderDual.ofDual I).property.radical))
  map_rel_iff' := fun {_ Q} ↦ (reverse h Q.property).symm

theorem analytic_germ (hA : AnalyticSubset R A) (x : R.space) :
    Analytic R x (setGerm R x A) := by
  obtain ⟨V,hv,m,s,hs⟩ := analytic_iff.mp hA x
  refine ⟨V,hv,m,s,setGerm_eq.mpr ?_⟩
  rw [← hs]
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  exact and_iff_left hy

theorem zero_bot (h : IsComplexSpace R) (x : R.space) :
    zeroGerm h (⊥ : Ideal (LocalRing R x)) = ⊤ :=
  top_unique ((le_zero h _ _).mpr bot_le)

theorem analytic_top (h : IsComplexSpace R) (x : R.space) :
    Analytic R x ⊤ := zero_bot h x ▸ zero_analytic h ⊥

theorem germ_top (h : IsComplexSpace R) (x : R.space) :
    germIdeal R x ⊤ = (⊥ : Ideal (LocalRing R x)).radical := by
  rw [← zero_bot h x,theorem_2_37]

theorem germ_bot (x : R.space) : germIdeal R x ⊥ = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  change (1 : LocalRing R x) ∈ (vanishing R ∅).atPoint x
  have e := (vanishing R ∅).germ_mem (x := x) (U := ⊤) (by trivial)
    ((vanishing_iff (1 : Sections R.space ⊤)).mpr (fun _ he ↦ he.elim))
  exact (map_one (germAt R (U := ⊤) (x := x) trivial)) ▸ e

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
