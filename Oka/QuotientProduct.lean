module

public import Oka.QuotientValues

/-! Pointwise products and continuity of the functions represented by quotient sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


theorem value_product (s t : Sec (QuotientSheaf A Z) U) :
    ∃ u : Sec (QuotientSheaf A Z) U, ∀ x : U, ∀ hx : x.val ∈ Z,
      value x hx u = value x hx s * value x hx t := by
  let m := quotientMap A Z
  choose D i hd l hl using fun x : U => epi_lifts m inferInstance U s x x.property
  let v (x : U) : Sec (QuotientSheaf A Z) (D x) :=
    (show Coeff A.R (D x) from l x) • rst _ (i x) t
  have hv (x : U) (W : Opens X) (j : W ≤ D x) (y : W) (hy : y.val ∈ Z) :
      value y hy (rst _ j (v x)) =
        value ⟨y.val,i x (j y.property)⟩ hy s * value ⟨y.val,i x (j y.property)⟩ hy t := by
    rw [value_res,value_smul,value_res,value_of_lift ⟨y.val,i x (j y.property)⟩ hy s (i x) (j y.property) (l x) (hl x)]
  have he (x y : U) (W : Opens X) (j : W ≤ D x) (k : W ≤ D y) :
      rst _ j (v x) = rst _ k (v y) := values_ext _ _ fun z hz =>
    (hv x W j z hz).trans (hv y W k z hz).symm
  obtain ⟨u,hu⟩ := rr_glue (under (QuotientSheaf A Z)) D i
    (fun x hx => ⟨⟨x,hx⟩,hd _⟩) v he
  refine ⟨u,fun x hx => ?_⟩
  let y : D x := ⟨x.val,hd x⟩
  have e := (value_res (A := A) (i x) y hx u).symm
  rw [show rst _ (i x) u = v x from hu x] at e
  refine e.trans ?_
  simpa only [rst_id] using hv x (D x) le_rfl y hx

theorem value_continuous {T : Type} [TopologicalSpace T] (j : T → X) (hj : Continuous j)
    (i : ∀ x, j x ∈ U) (h : ∀ x, j x ∈ Z) (s : Sec (QuotientSheaf A Z) U) :
    Continuous (fun x => value ⟨j x,i x⟩ (h x) s) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨W,k,hw,t,ht⟩ := epi_lifts (quotientMap A Z) inferInstance U s (j x) (i x)
  change ContinuousAt (fun y => value ⟨j y,i y⟩ (h y) s) x
  rw [ContinuousAt,tendsto_def]
  intro P hp
  rw [value_of_lift _ _ _ k hw t ht] at hp
  have e := (A.cont t).continuousAt.preimage_mem_nhds hp
  rw [nhds_subtype_eq_comap] at e
  obtain ⟨Q,hQ,hq⟩ := e
  filter_upwards [(hj.tendsto x) hQ,(hj.tendsto x) (W.isOpen.mem_nhds hw)] with y hy hy'
  change value ⟨j y,i y⟩ (h y) s ∈ P
  rw [value_of_lift ⟨j y,i y⟩ (h y) s k hy' t ht]
  exact hq (a := ⟨j y,hy'⟩) hy
end Oka.Grauert.Remmert
