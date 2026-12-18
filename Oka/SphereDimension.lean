module

public import Oka.SphereIdeal
public import Oka.SphereSplit

/-! The first cohomology of a finite reduced ideal, as a complex vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre Remmert


theorem h1_structure : Subsingleton ((under O.unit).H 1) :=
  vanishing_of_exact (injectiveResolution O.unit) 0 (sheaf_exact _)

variable {D : Set Sphere} {p : Sphere}

def evaluationEquiv (h : D.Finite) (hp : p ∉ D) :
    let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal (insert p D)) 1
    (D → ℂ) ≃ₗ[ℂ] (under (O.vanishingIdeal (insert p D))).H 1 := by
  let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal (insert p D)) 1
  have e : Isolated (insert p D) := finite_isolated (h.insert p)
  exact LinearEquiv.ofBijective (obstructions sphere_atlas e)
    ⟨obstructions_injective sphere_atlas e hp global_constant,
      obstructions_surjective sphere_atlas e hp h1_structure⟩

theorem dimension_insert (h : D.Finite) (hp : p ∉ D) :
    let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal (insert p D)) 1
    Module.finrank ℂ ((under (O.vanishingIdeal (insert p D))).H 1) = D.ncard := by
  let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal (insert p D)) 1
  let _ := h.fintype
  exact (evaluationEquiv h hp).finrank_eq.symm.trans
    ((Module.finrank_pi ℂ).trans (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq D)))

theorem dimension_h1 :
    let _ := complexModule sphere_atlas.scalars ideal 1
    Module.finrank ℂ ((under ideal).H 1) = 1 := by
  have h : zeroPoint ∉ ({infinityPoint} : Set Sphere) := distinct
  exact (dimension_insert (finite_singleton _) h).trans (ncard_singleton _)


/-- Removing one marked point gives the formula independent of that choice. -/
theorem dimension_finite (h : D.Finite) (hne : D.Nonempty) :
    let _ := complexModule sphere_atlas.scalars (O.vanishingIdeal D) 1
    Module.finrank ℂ ((under (O.vanishingIdeal D)).H 1) = D.ncard - 1 := by
  obtain ⟨p,hp⟩ := hne
  have h' : (D \ {p}).Finite := h.sdiff
  have e : insert p (D \ {p}) = D := insert_sdiff_singleton.trans (insert_eq_of_mem hp)
  have ht := dimension_insert h' (p := p) (by simp)
  rw [e,ncard_sdiff_singleton_of_mem hp] at ht
  exact ht

end Oka.Grauert.ProjectiveLine
