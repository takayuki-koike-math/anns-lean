module

public import Oka.ImageAnnihilator
public import Oka.AbGlue

/-! Evaluation of a quotient section at a point of the reduced locus using any local lift. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {p : X} {U V W : Opens X}
open Cartan


theorem quotient_eq_iff (E : Set X) {a b : Coeff A.R U} :
    action (quotientMap A E) U a = action (quotientMap A E) U b ↔
    ∀ x : U, x.val ∈ E → A.ev x a = A.ev x b := by
  rw [← sub_eq_zero,← map_sub,quotient_zero_iff]
  simp only [Functions.vanishes,map_sub,sub_eq_zero]

theorem exists_value (x : U) (hx : x.val ∈ E) (s : Sec (QuotientSheaf A E) U) :
    ∃ z : ℂ, ∀ (V : Opens X) (i : V ≤ U) (h : x.val ∈ V) (a : Coeff A.R V),
      action (quotientMap A E) V a = rst _ i s → A.ev ⟨x.val,h⟩ a = z := by
  let m := quotientMap A E
  obtain ⟨W,j,hw,b,hb⟩ := epi_lifts m inferInstance U s x x.property
  refine ⟨A.ev ⟨x.val,hw⟩ b,?_⟩
  intro V i h a ha
  let k : V ⊓ W ≤ V := inf_le_left
  let l : V ⊓ W ≤ W := inf_le_right
  have he : action m _ (rst A.unit k a) = action m _ (rst A.unit l b) := by
    rw [action_res,action_res,ha,hb,rst_rst,rst_rst]
  have e := (quotient_eq_iff (A := A) E).mp he ⟨x.val,h,hw⟩ hx
  exact (A.res k ⟨x.val,h,hw⟩ a).symm.trans (e.trans (A.res l ⟨x.val,h,hw⟩ b))

def value (x : U) (hx : x.val ∈ E) (s : Sec (QuotientSheaf A E) U) :=
  (exists_value x hx s).choose

theorem value_of_lift (x : U) (hx : x.val ∈ E) (s : Sec (QuotientSheaf A E) U)
    (i : V ≤ U) (h : x.val ∈ V) (a : Coeff A.R V)
    (ha : action (quotientMap A E) V a = rst _ i s) :
    value x hx s = A.ev ⟨x.val,h⟩ a :=
  ((exists_value x hx s).choose_spec V i h a ha).symm

theorem value_map (x : U) (hx : x.val ∈ E) (a : Coeff A.R U) :
    value x hx (action (quotientMap A E) U a) = A.ev x a :=
  value_of_lift x hx _ le_rfl x.property a (by simp)

theorem value_res (i : V ≤ U) (x : V) (hx : x.val ∈ E)
    (s : Sec (QuotientSheaf A E) U) :
    value x hx (rst _ i s) = value ⟨x.val,i x.property⟩ hx s := by
  obtain ⟨W,j,hw,b,hb⟩ := epi_lifts (quotientMap A E) inferInstance V
    (rst _ i s) x x.property
  rw [value_of_lift _ _ _ j hw b hb]
  rw [rst_rst] at hb
  exact (value_of_lift ⟨x.val,i x.property⟩ hx s (j.trans i) hw b hb).symm


theorem value_zero (x : U) (hx : x.val ∈ E) :
    value x hx (0 : Sec (QuotientSheaf A E) U) = 0 := by
  simpa only [map_zero] using value_map x hx (0 : Coeff A.R U)

theorem value_add (x : U) (hx : x.val ∈ E) (s t : Sec (QuotientSheaf A E) U) :
    value x hx (s+t) = value x hx s + value x hx t := by
  let m := quotientMap A E
  obtain ⟨V,i,hv,a,ha⟩ := epi_lifts m inferInstance U s x x.property
  obtain ⟨W,j,hw,b,hb⟩ := epi_lifts m inferInstance U t x x.property
  let k : V ⊓ W ≤ V := inf_le_left
  let l : V ⊓ W ≤ W := inf_le_right
  rw [value_of_lift x hx s i hv a ha, value_of_lift x hx t j hw b hb,
    value_of_lift x hx (s+t) (k.trans i) ⟨hv,hw⟩
      (ρ A.R k a + ρ A.R l b) ?_,map_add,A.res,A.res]
  change action m _ (rst A.unit k a + rst A.unit l b) = _
  rw [map_add,action_res,action_res,ha,hb,rst_rst,rst_rst]
  exact (map_add _ _ _).symm

theorem value_smul (x : U) (hx : x.val ∈ E) (a : Coeff A.R U)
    (t : Sec (QuotientSheaf A E) U) :
    value x hx (a • t) = A.ev x a * value x hx t := by
  obtain ⟨W,j,hw,b,hb⟩ := epi_lifts (quotientMap A E) inferInstance U t x x.property
  let c : Coeff A.R W := b
  rw [value_of_lift x hx t j hw b hb,
    value_of_lift x hx (a • t) j hw (ρ A.R j a * c) ?_,map_mul,A.res]
  change action (quotientMap A E) W (ρ A.R j a • b) = _
  rw [map_smul,hb,rst_smul]

def eval (x : U) (hx : x.val ∈ E) : Sec (QuotientSheaf A E) U →+ ℂ where
  toFun := value x hx
  map_zero' := value_zero x hx
  map_add' := value_add x hx

theorem values_zero (s : Sec (QuotientSheaf A E) U)
    (h : ∀ x : U, ∀ hx : x.val ∈ E, value x hx s = 0) : s = 0 := by
  let m := quotientMap A E
  choose D i hd f hf using fun x : U => epi_lifts m inferInstance U s x x.property
  apply rr_eq (under (QuotientSheaf A E)) D i (fun x hx => ⟨⟨x,hx⟩,hd _⟩)
  intro x
  change rst _ (i x) s = rst (QuotientSheaf A E) (i x) 0
  rw [rst_zero,← hf]
  apply (quotient_zero_iff (A := A) E _).mpr
  intro y hy
  exact (value_of_lift ⟨y.val,i x y.property⟩ hy s (i x) y.property (f x) (hf x)).symm.trans
    (h _ hy)

theorem values_ext (s t : Sec (QuotientSheaf A E) U)
    (h : ∀ x : U, ∀ hx : x.val ∈ E, value x hx s = value x hx t) : s = t := by
  apply sub_eq_zero.mp
  apply values_zero
  intro x hx
  change eval x hx (s-t) = 0
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr (h x hx))

end Oka.Grauert.Remmert
