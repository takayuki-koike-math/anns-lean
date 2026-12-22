module

public import ANNS.ChapterIII.PolePartition

/-! # ANNS (365). The smooth error after gluing principal parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
variable {P B}
variable {u : J → X → ℂ}
namespace Windows
variable (D : Windows P)

def error (ρ a : J → J → X → ℂ) (u : J → X → ℂ) (i : J) (x : X) : ℂ :=
  ∑ b ∈ D.labels, residual ρ a u i (D.index b) x * D.alpha b x

def correction (ρ a : J → J → X → ℂ) (u : J → X → ℂ) (i : J) (x : X) : ℂ :=
  -u i x + D.error ρ a u i x

theorem term (hρ : P.Unitary ρ) (ha : P.Hol a) (h : P.Solution B ρ a k u)
    (hi : z ∈ P.U i) (b : S) :
    ∀ᶠ y in 𝓝 z.val, Nice A (fun x => residual ρ a u i (D.index b) x * D.alpha b x) y := by
  by_cases hb : z ∈ P.U (D.index b)
  · filter_upwards [near_error hρ ha h hi hb,D.near_total z] with y he hy
    exact he.mul (D.alpha_nice b hy)
  filter_upwards [(D.near_zero hb).eventually_nhds] with y hy
  apply (Nice.of_good (show A.Good (fun _ => (0:ℂ)) y from analyticAt_const)).congr
  filter_upwards [hy] with x hx
  rw [hx,mul_zero]

theorem near_correction (hρ : P.Unitary ρ) (ha : P.Hol a) (h : P.Solution B ρ a k u)
    (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 z.val, Nice A (D.correction ρ a u i) y := by
  have he : ∀ᶠ y in 𝓝 z.val, ∀ b ∈ D.labels,
      Nice A (fun x => residual ρ a u i (D.index b) x * D.alpha b x) y :=
    (eventually_all_finite D.labels.finite_toSet).mpr fun b _ => D.term hρ ha h hi b
  filter_upwards [near_polynomial (h.poly i) hi,he] with y hy hv
  exact (nice_neg hy).add (nice_sum
    (F := fun b x => residual ρ a u i (D.index b) x * D.alpha b x) D.labels hv)

theorem error_order (h : P.Solution B ρ a k u) (hi : z ∈ P.U i) :
    Remainder A (P.w i) z.val (k+1) (D.error ρ a u i) := by
  have hz : Remainder A (P.w i) z.val (k+1) (fun _ => 0) := by
    apply (Remainder.power (Nice.of_good (P.good_w hi)) (le_refl (k+1))
      (Nice.of_good (show A.Good (fun _ => (0:ℂ)) z.val from analyticAt_const))).congr
    exact Eventually.of_forall fun _ => mul_zero _
  have hb (b : S) : Remainder A (P.w i) z.val (k+1)
      (fun y => residual ρ a u i (D.index b) y * D.alpha b y) := by
    by_cases e : z ∈ P.U (D.index b)
    · exact (h.error i (D.index b) z hi e).mul (D.alpha_nice b (D.total_ne z))
    apply hz.congr
    filter_upwards [D.near_zero e] with y hy
    rw [hy,mul_zero]
  unfold error
  induction D.labels using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hz
  | @insert b L he ih =>
    simp only [Finset.sum_insert he]
    exact (hb b).add ih

theorem error_vanish (h : P.Solution B ρ a k u) (hi : z ∈ P.U i) :
    D.error ρ a u i z.val = 0 := by
  obtain ⟨C,_,he⟩ := (D.error_order h hi).estimate
  have e := he.self_of_nhds
  rw [P.zero hi,norm_zero,zero_pow (Nat.succ_ne_zero k),mul_zero] at e
  exact norm_le_zero_iff.mp e

end Windows

end ANNS.ChapterIII.UedaLevi
