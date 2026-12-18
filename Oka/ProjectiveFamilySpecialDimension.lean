module

public import Oka.ProjectiveFamilyDimension
public import Oka.CohomologyZeroMap

/-! The jump of the fibre dimensions at the distinguished point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


open Cartan Serre Remmert

theorem special_higher (hD : D.Finite) (q : ℕ) :
    numbers plane family (J b D) (q+1) b = sphereDim (O.vanishingIdeal D) (q+1) := by
  let S := extraRow b D
  have ha : Isolated (locus b D) := finite_isolated (hD.image _)
  have hh (n : ℕ) : Subsingleton ((under S.X₁).H (n+1)) :=
    quotient_acyclic totalAtlas ha n
  have he : totalDim S.X₂ (q+1) = totalDim S.X₃ (q+1) :=
    let _ := complexModule totalAtlas.scalars S.X₂ (q+1)
    let _ := complexModule totalAtlas.scalars S.X₃ (q+1)
    (removeKernel totalAtlas.scalars (q+1) (extra_exact b D) (hh q) (hh (q+1))).finrank_eq
  exact (number_dim b D b _).trans ((totalIso (middleIso b D).symm _).trans
    (he.trans ((totalIso (specialIso b D) _).trans (along_dim b _ _))))

theorem special_vanish (hne : D.Nonempty) :
    Subsingleton ((under (extraRow b D).X₃).H 0) := by
  let _ := complexModule totalAtlas.scalars (special b D) 0
  let _ := complexModule totalAtlas.scalars (extraRow b D).X₃ 0
  let e := linearIso totalAtlas.scalars 0 (specialIso b D)
  let d := FiniteComparison.cohomology (ClosedSupport.finite (embedding b))
    (under (O.vanishingIdeal D)) 0
  have hi : Function.Injective (fun x : (under (extraRow b D).X₃).H 0 => d.symm (e x)) :=
    d.symm.injective.comp e.injective
  exact ⟨fun x y => hi ((hzero_ideal hne).elim _ _)⟩

theorem extra_rank (hD : D.Finite) :
    totalDim (extraRow b D).X₁ 0 = D.ncard := by
  let Q := QuotientSheaf A (locus b D)
  have h : (locus b D).Finite := hD.image _
  let _ := h.fintype
  let _ := sectionsModule totalAtlas.scalars Q
  let _ := complexModule totalAtlas.scalars Q 0
  exact (zeroEquiv totalAtlas.scalars Q).finrank_eq.symm.trans
    ((quotientEquiv totalAtlas (finite_isolated h)).finrank_eq.trans
      ((Module.finrank_pi ℂ).trans (Nat.card_eq_fintype_card.symm.trans
        ((Nat.card_coe_set_eq _).trans (Set.ncard_image_of_injective _ (embedding b).injective)))))

theorem special_zero (hD : D.Finite) (hne : D.Nonempty) :
    numbers plane family (J b D) 0 b = D.ncard := by
  let S := extraRow b D
  let _ := complexModule totalAtlas.scalars S.X₁ 0
  let _ := complexModule totalAtlas.scalars S.X₂ 0
  have he : totalDim S.X₁ 0 = totalDim S.X₂ 0 :=
    (removeQuotient totalAtlas.scalars (extra_exact b D) (special_vanish b D hne)).finrank_eq
  exact (number_dim b D b _).trans ((totalIso (middleIso b D).symm _).trans
    (he.symm.trans (extra_rank b D hD)))

end Oka.Grauert.ProjectiveFamily
