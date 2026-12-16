module

public import Oka.SupportSeparation

/-! A uniform local bound for the size of every interpolating fibre, including near non-finite fibres. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {p : Y} {U : Opens X}


theorem generators_near (g : Map A B f) (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (K : Type) (_ : Fintype K)
      (s : K → Sec (QuotientSheaf A Z) (pre f V)),
      ∀ (y : Y) (W : Opens Y) (i : W ≤ V) (t : Sec (QuotientSheaf A Z) (pre f W)), y ∈ W →
        ∃ (D : Opens Y) (j : D ≤ W), y ∈ D ∧ ∃ a : K → Coeff B.R D,
          (∑ k, pull g.ringMap D (a k) • rst _ (pre_le f (j.trans i)) (s k)) =
            rst _ (pre_le f j) t := by
  let F := QuotientSheaf A Z
  obtain ⟨V,hv,K,fk,s,hs⟩ := SiteSections.getSections _ ht p
  refine ⟨V,hv,K,fk,fun k => upstairs g.ringMap F V (s k),?_⟩
  intro y W i t hw
  obtain ⟨D,j,r,hd,a,ha⟩ := hs W i ((upstairs g.ringMap F W).symm t) y hw
  refine ⟨D,j,hd,a,?_⟩
  have e := congrArg (upstairs g.ringMap F D) ha
  rw [map_sum] at e
  exact e

theorem interpolating_bound (g : Map A B f)
    (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ), ∀ y ∈ V, Interpolates A f y Z →
      (Z ∩ Fiber f y).Finite ∧ (Z ∩ Fiber f y).ncard ≤ m := by
  obtain ⟨V,hp,K,fk,t,hu⟩ := generators_near g ht p
  refine ⟨V,hp,Fintype.card K,?_⟩
  intro y hv h
  have hi := finite g ht h
  refine ⟨hi,?_⟩
  let E := hi.toFinset
  have he : (E : Set X) ⊆ Z ∩ Fiber f y := by simp [E]
  have hZ : (E : Set X) ⊆ Z := he.trans inter_subset_left
  have hf : (E : Set X) ⊆ Fiber f y := he.trans inter_subset_right
  let z : E → Fiber f y := fun i => ⟨i.val,hf i.property⟩
  let v (k : K) (i : E) := value (atFibre hv (z i)) (hZ i.property) (t k)
  suffices hcard : Fintype.card E ≤ Fintype.card K by
    rw [Fintype.card_coe] at hcard
    have eq : (E : Set X) = Z ∩ Fiber f y := by simp [E]
    rw [← eq,Set.ncard_coe_finset]
    exact hcard
  apply rank_bound v
  intro i
  obtain ⟨W,hw,s,hs⟩ := h E hZ hf E.finite_toSet (fun j => @ite ℂ (j = i) (Classical.propDecidable _) 1 0)
  let l : V ⊓ W ≤ V := inf_le_left
  let r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨D,k,hd,a,ha⟩ := hu y _ l (rst _ (pre_le f r) s) ⟨hv,hw⟩
  refine ⟨fun w => B.ev ⟨y,hd⟩ (a w),?_⟩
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

end Oka.Grauert.SupportedFibres
