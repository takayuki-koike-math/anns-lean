module

public import Oka.JetInterpolationEquation
public import Oka.StalkPrimary

/-! Local ideals with maximal radical may vary from point to point. Arbitrary powers of them still impose only finite jets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (d : Remmert.Isolated E) (b : Atlas B) (hM : Coherent S M) (hN : Coherent S N)
variable (w : M ⟶ N)

include b in
theorem contains_power (p : Y) (J : Ideal (stalk S p)) (h : Locality.AtPoint D p J) (n : ℕ) :
    let _ := StalkRing.ring D p
    ∃ k : ℕ, maximal D p ^ k ≤ J ^ n := by
  let _ := StalkRing.ring D p
  have := StalkRing.noetherian D b p
  have e : maximal D p ≤ J.radical := h
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg e (IsNoetherian.noetherian _)
  exact ⟨k*n,by rw [pow_mul]; exact pow_le_pow_left' hk n⟩

include b in
theorem cofinal (p : Y) (J : Ideal (stalk S p)) (h : Locality.AtPoint D p J) (n : ℕ) :
    ∃ k : ℕ, ∀ v : G c M p, v ∈ power D c M p k → FormalLifts.InPower c p J M n v := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  obtain ⟨k,hk⟩ := contains_power D b p J h n
  exact ⟨k,fun _ h => Submodule.smul_mono hk le_rfl h⟩


variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] (H : IsStein B)
variable (A : ∀ y : E, Ideal (stalk S y.val)) (ha : ∀ y, Locality.AtPoint D y.val (A y))
include D d b hM H ha
theorem primary (n : E → ℕ) (v : ∀ y : E, G c M y.val) :
    ∃ s : Sec M ⊤, ∀ y : E, FormalLifts.InPower c y.val (A y) M (n y)
      (atPoint c M y.val s - v y) := by
  choose k hk using fun y : E => cofinal D c (M := M) b y.val (A y) (ha y) (n y)
  obtain ⟨s,hs⟩ := jets D c b hM H d k v
  exact ⟨s,fun y => hk y _ (hs y)⟩

include hN in
theorem primary_equation (s : Sec N ⊤) (hs : ∃ t, action w ⊤ t = s)
    (n : E → ℕ) (v : ∀ y : E, G c M y.val)
    (h : ∀ y : E, morph c y.val w (v y) = atPoint c N y.val s) :
    ∃ t, action w ⊤ t = s ∧ ∀ y : E, FormalLifts.InPower c y.val (A y) M (n y)
      (atPoint c M y.val t - v y) := by
  choose k hk using fun y : E => cofinal D c (M := M) b y.val (A y) (ha y) (n y)
  obtain ⟨t,ht,hv⟩ := equation D c d b hM hN w H s hs k v h
  exact ⟨t,ht,fun y => hk y _ (hv y)⟩
end Oka.Grauert.JetInterpolation
