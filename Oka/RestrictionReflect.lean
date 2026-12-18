module

public import Oka.RestrictionEquiv

/-! At a subspace point the direct image has the original stalk, even when the embedding is not closed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R}
variable (K)

abbrev projection (p : E) := evaluate D c (𝟙 (push (map D E) K)) p

theorem projection_bijective (p : E) :
    Function.Bijective (projection D c K p) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y h
    obtain ⟨U,_,hp,s,rfl⟩ := ComplexStalk.repr y (show p.val ∈ (⊤ : Opens Y) from trivial)
    rw [projection,evaluate_germ] at h
    obtain ⟨P,hq,i,e⟩ := ComplexStalk.vanishes h
    obtain ⟨V,rfl⟩ := ambient P
    have j : U ⊓ V ≤ U := inf_le_left
    have k : cut E (U ⊓ V) ≤ cut E V := cut_le E inf_le_right
    have l : rst (push (map D E) K) j s = 0 := by
      have a := congrArg (rst K k) e
      rw [rst_rst,rst_zero] at a
      exact a
    rw [← ComplexStalk.at_res _ j ⟨hp,hq⟩,l,ComplexStalk.at_zero]
  · intro y
    obtain ⟨P,_,hp,s,rfl⟩ := ComplexStalk.repr y (show p ∈ (⊤ : Opens E) from trivial)
    obtain ⟨U,rfl⟩ := ambient P
    exact ⟨ComplexStalk.germ c (push (map D E) K) (show p.val ∈ U from hp) s,
      evaluate_germ D c (𝟙 (push (map D E) K)) (p := p) hp s⟩

theorem descend_id_injective (p : E) :
    Function.Injective (descend D c (𝟙 (push (map D E) K)) p) := by
  let _ := structureAt c (push (map D E) K) p.val
  intro x y e
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg _ ((projection_bijective D c K p).1 (a₁ := z) (a₂ := w) e)
end Oka.Grauert.Restriction
