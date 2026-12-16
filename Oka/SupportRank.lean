module

public import Oka.SupportInterpolation
public import Oka.SupportReduction

/-! A local bound on the number of points on which the reduced support admits independent interpolation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {U' W' : Opens X}



theorem finite (g : Map A B f)
    (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType)
    (h : Interpolates A f p Z) : (Z ∩ Fiber f p).Finite := by
  obtain ⟨V,hv,K,fk,t,hu⟩ := span g ht p
  by_contra hn
  have hi : (Z ∩ Fiber f p).Infinite := hn
  obtain ⟨E,he,hnc⟩ := hi.exists_subset_card_eq (Fintype.card K + 1)
  have hZ : (E : Set X) ⊆ Z := he.trans inter_subset_left
  have hf : (E : Set X) ⊆ Fiber f p := he.trans inter_subset_right
  let z : E → Fiber f p := fun i => ⟨i.val,hf i.property⟩
  let v (k : K) (i : E) := value (atFibre hv (z i)) (hZ i.property) (t k)
  suffices hcard : Fintype.card E ≤ Fintype.card K by
    rw [Fintype.card_coe,hnc] at hcard
    omega
  apply rank_bound v
  intro i
  obtain ⟨W,hw,s,hs⟩ := h E hZ hf E.finite_toSet (fun j => @ite ℂ (j = i) (Classical.propDecidable _) 1 0)
  let l : V ⊓ W ≤ V := inf_le_left
  let r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨D,k,hd,a,ha⟩ := hu _ l (rst _ (pre_le f r) s) ⟨hv,hw⟩
  refine ⟨fun w => B.ev ⟨p,hd⟩ (a w),?_⟩
  intro j
  rw [rst_rst] at ha
  have eq := congrArg (Remmert.eval (atFibre hd (z j)) (hZ j.property)) ha
  rw [map_sum] at eq
  have e := value_res (pre_le f (k.trans r)) (atFibre hd (z j)) (hZ j.property) s
  refine Eq.trans ?_ (eq.trans (e.trans (hs j)))
  apply Finset.sum_congr rfl
  intro w _
  change _ = value (atFibre hd (z j)) (hZ j.property) _
  rw [value_smul,g.ev,value_res]
  exact congrArg (fun x : D => B.ev x (a w) * v w j) (Subtype.ext (z j).property.symm)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem finite_of_off (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M)
    (hM : Coherent R M) (hz : ∀ (E : Set X) (h : E ⊆ moduleSupport M),
      E ⊆ Fiber f p → E.Finite → p ∉ moduleSupport (Relative.derived u.σ (relativeIdeal T h) 1)) :
    (moduleSupport M ∩ Fiber f p).Finite := by
  have hi := support_analytic_thickening T a hM
  have hs : moduleSupport (QuotientSheaf A (moduleSupport M)) ⊆ moduleSupport M := by
    rw [quotient_support,(support_closed M).closure_eq]
  have he := proper_on_support g a b (hf.mono hs) (quotient_coherent a hi) 0
  exact finite g (coherent_via_iso (zeroth g.ringMap _).symm he).1 (interpolate u a hz)
end Oka.Grauert.SupportedFibres
