module

public import Oka.JetInterpolationPrimary
public import Oka.FormalComparisonMiddle

/-! Approximation of arbitrarily prescribed formal solutions of a sheaf equation. The formal solutions need not be algebraic or convergent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank FormalComparison
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (d : Remmert.Isolated E) (b : Atlas B) (hM : Coherent S M) (hN : Coherent S N)
variable (w : M ⟶ N)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] (H : IsStein B)

omit [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] in
theorem rep_add (p : Y) (J : Ideal (stalk S p)) {n : ℕ} {x y : G c M p}
    {v : complete c M p D J} (h : Represents D c p J M v n x) :
    Represents D c p J M (v + into c M p D J y) n (x+y) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let v₀ : AdicCompletion J (G c M p) := v
  change AdicCompletion.eval J (G c M p) n v₀ = (J^n • (⊤ : Submodule (stalk S p) (G c M p))).mkQ x at h
  change AdicCompletion.eval J (G c M p) n (v₀ + AdicCompletion.of J _ y) =
    (J^n • (⊤ : Submodule (stalk S p) (G c M p))).mkQ (x+y)
  rw [map_add,h,AdicCompletion.eval_of,map_add]

include b hM hN in
omit [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] in
theorem solution (p : Y) (J : Ideal (stalk S p)) (t : G c M p) (v : complete c M p D J)
    (e : completed D c p J w v = into c N p D J (morph c p w t)) (n : ℕ) :
    ∃ x, morph c p w x = morph c p w t ∧ Represents D c p J M v n x := by
  obtain ⟨z,hz⟩ := (kernel_exact D c p J w b hM.1 hN.1 (v - into c M p D J t)).mp
    (by rw [map_sub,completed_into,e,sub_self])
  obtain ⟨x,hx⟩ := represents D c p J (z := z) n
  refine ⟨morph c p (kernel.ι w) x + t,by rw [map_add,zero_morph c (kernel.condition w),zero_add],?_⟩
  have h := rep_add D c p J (y := t) (map_rep D c p J (kernel.ι w) hx)
  rwa [hz,sub_add_cancel] at h

variable (A : ∀ y : E, Ideal (stalk S y.val)) (ha : ∀ y, Locality.AtPoint D y.val (A y))
include d b hM H ha
theorem formal (n : E → ℕ) (v : ∀ y : E, complete c M y.val D (A y)) :
    ∃ s : Sec M ⊤, ∀ y : E,
      Represents D c y.val (A y) M (v y) (n y) (atPoint c M y.val s) := by
  choose x hx using fun y : E => represents D c y.val (A y) (K := M) (z := v y) (n y)
  obtain ⟨s,hs⟩ := primary D c d b hM H A ha n x
  refine ⟨s,fun y => (rep_change _ _ _ _ (hx y)).mpr ?_⟩
  let _ := structureAt c M y.val
  unfold FormalLifts.InPower
  rw [← neg_sub]
  exact Submodule.neg_mem _ (hs y)

include hN
theorem formal_solution (s : Sec N ⊤) (hs : ∃ t, action w ⊤ t = s)
    (n : E → ℕ) (v : ∀ y : E, complete c M y.val D (A y))
    (h : ∀ y : E, completed D c y.val (A y) w (v y) =
      into c N y.val D (A y) (atPoint c N y.val s)) :
    ∃ t, action w ⊤ t = s ∧ ∀ y : E,
      Represents D c y.val (A y) M (v y) (n y) (atPoint c M y.val t) := by
  obtain ⟨t,rfl⟩ := hs
  choose x hx he using fun y : E =>
    solution D c b hM hN w y.val (A y) (atPoint c M y.val t) (v y) (by rw [at_map,h]) (n y)
  obtain ⟨u,hu,hv⟩ := primary_equation D c d b hM hN w H A ha _ ⟨t,rfl⟩ n x
    (fun y => (hx y).trans (at_map c w t y.val))
  refine ⟨u,hu,fun y => (rep_change _ _ _ _ (he y)).mpr ?_⟩
  let _ := structureAt c M y.val
  unfold FormalLifts.InPower
  rw [← neg_sub]
  exact Submodule.neg_mem _ (hv y)
end Oka.Grauert.JetInterpolation
