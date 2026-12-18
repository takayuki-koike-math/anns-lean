module

public import Oka.AnalyticDimensionThrough
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Krull's height theorem gives the lower estimate for the dimension after adjoining a local equation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

open scoped ENat

variable {R : Type*} [CommRing R]

theorem quotient_radical (I : Ideal R) :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) := by
  refine le_antisymm (quotient_le Ideal.le_radical) ?_
  rw [ringKrullDim_quotient,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  apply coheight_le
  intro r hr
  obtain ⟨n,h⟩ := hr
  exact p.val.isPrime.mem_of_pow_mem n ((show I ≤ p.val.asIdeal from p.property) h)

theorem quotient_lower [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) (t : R)
    (h : I ⊔ Ideal.span {t} ≠ ⊤) :
    ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ (I ⊔ Ideal.span {t})) + 1 := by
  have hi : I ≠ ⊤ := fun l => h (by rw [l,top_sup_eq])
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  let _ : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let u := Ideal.Quotient.mk I
  have b : Ideal.map u (Ideal.span {t}) ≠ ⊤ := by
    intro e
    have l := Ideal.comap_map_of_surjective' u (Ideal.Quotient.mk_surjective) (Ideal.span {t})
    rw [e,Ideal.comap_top,show RingHom.ker u = I from Ideal.mk_ker] at l
    exact h ((sup_comm _ _).trans l.symm)
  have k : ({u t} : Set (R ⧸ I)) ⊆ Ring.jacobson (R ⧸ I) := by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact singleton_subset_iff.mpr (IsLocalRing.le_maximalIdeal b
      (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
  have r := ringKrullDim_le_ringKrullDim_quotient_add_encard _ k
  rw [Set.encard_singleton,WithBot.coe_one] at r
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {t})),
    Ideal.map_span,image_singleton]
  exact r
end Oka.Grauert.AnalyticDimension
