module

public import Oka.NullIdeal

/-! Local generators of the ideal of a reduced subspace lift and generate modulo the kernel of reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable {Z : Set Y} {I : Type} [Fintype I]

abbrev down (t : Sec (sheaf D Z) U) : Sec (B.vanishingIdeal Z) U :=
  ⟨_,eval D t⟩

theorem lift_generators (s : I → Sec (B.vanishingIdeal Z) U) (hp : p ∈ U) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧ ∃ t : I → Sec (sheaf D Z) W,
      ∀ j, down D (t j) = rst (B.vanishingIdeal Z) i (s j) := by
  obtain ⟨W,i,hw,a,ha⟩ := D.lift_coeff (fun j => (s j).val) hp
  have k (j) : B.vanishes Z (D.map W (a j)) := by
    rw [ha]
    exact (rst (B.vanishingIdeal Z) i (s j)).property
  exact ⟨W,i,hw,fun j => ⟨a j,k j⟩,fun j => Subtype.ext (ha j)⟩

theorem expand_mod (s : I → Sec (sheaf D Z) U)
    (hs : Generates (B.vanishingIdeal Z) (fun j => down D (s j))) (i : W ≤ U)
    (v : Sec (sheaf D Z) W) (hp : p ∈ W) :
    ∃ (V : Opens Y) (k : V ≤ W), p ∈ V ∧ ∃ a : I → Coeff S V,
      D.map V (ρ S k v.val - ∑ j, a j * ρ S (k.trans i) (s j).val) = 0 := by
  obtain ⟨T,l,ht,c,hc⟩ := hs.expand i (down D v) p hp
  have e := congrArg (fun z : Sec (B.vanishingIdeal Z) T => z.val) hc
  change (∑ j, c j • rst (B.vanishingIdeal Z) (l.trans i) (down D (s j))).val = _ at e
  rw [Submodule.coe_sum] at e
  change (∑ j, c j * ρ B.R (l.trans i) (D.map U (s j).val)) =
    ρ B.R l (D.map W v.val) at e
  obtain ⟨V,k,hv,a,ha⟩ := D.lift_coeff c ht
  refine ⟨V,k.trans l,hv,a,?_⟩
  have h := congrArg (ρ B.R k) e.symm
  simp only [map_sum,map_mul,Transfer.rr] at h
  simp only [map_sub,map_sum,map_mul,D.map_res,ha,sub_eq_zero]
  exact h
end Oka.Grauert.Nullstellensatz
