module

public import ANNS.ChapterIII.FiberModuliRate
public import ANNS.ChapterIII.FiberDegreeSupport
public import ANNS.ChapterIII.FiberAnchoredEstimate

/-! # ANNS III.2.209. Uniform reciprocal bound for the nonzero distances in a finite orbit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}
variable {m : ℕ} {i : I}

variable [CompactSpace X] [T2Space X] (B : Atlas X)

theorem period (c : Class X Torus) (k : ℕ) :
    distanceSequence B c (k % addOrderOf c) = distanceSequence B c k := by
  unfold distanceSequence distances
  rw [mod_addOrderOf_nsmul]

theorem resonance (c : Class X Torus) (n : ℤ) :
    distanceSequence B c n.natAbs = 0 ↔ (addOrderOf c : ℤ) ∣ n := by
  let L := coordinates B
  unfold distanceSequence
  rw [← distance_signed,quotient_zero_iff B L.equiv L.larger,addOrderOf_dvd_iff_zsmul_eq_zero]

theorem periodic_bound (c : Class X Torus) (hm : 0 < addOrderOf c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, ¬ (addOrderOf c : ℤ) ∣ n →
      1 ≤ C * distanceSequence B c n.natAbs := by
  obtain ⟨K,hK⟩ := Finite.bddAbove_range (fun k : Fin (addOrderOf c) =>
    (distanceSequence B c k.val)⁻¹)
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n hn
  have hp : 0 < distanceSequence B c n.natAbs :=
    lt_of_le_of_ne (distances_bound (coordinates B).larger c n.natAbs).1
      (Ne.symm (mt (resonance B c n).mp hn))
  rw [← div_le_iff₀ hp,one_div]
  apply le_trans _ (le_max_right _ _)
  exact hK ⟨⟨_,Nat.mod_lt n.natAbs hm⟩,congrArg Inv.inv (period B c n.natAbs)⟩

omit [CompactSpace X] [T2Space X] in
theorem constant_rate :
    Rate.Data (fun _ => 1) ∧ Rate.alpha (fun _ => 1) = 1 := by
  refine ⟨⟨fun _ _ => one_pos,1,one_pos,fun _ _ => le_rfl⟩,?_⟩
  exact (Rate.root_const one_pos).liminf_eq

end ANNS.ChapterIII.FiberExpansion.Overlap
