module

public import ANNS.ChapterIII.PolePatching

/-! # ANNS V.4.6. Equality of the squared pole norms on overlaps -/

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

def sectionVal (t : J → J → X → ℂ) (m : ℕ) (u : J → X → ℂ) (i : J) (x : X) : ℂ :=
  principal m (P.w i x) + D.correction (weight t m) (edge P t m) u i x

theorem transported (hρ : P.Unitary ρ) (hi : z ∈ P.U i) (hj : z ∈ P.U j)
    (he : ∀ l, z ∈ P.U l → ∀ᶠ y in 𝓝 z.val, delta ρ a i j l y = 0)
    (u : J → X → ℂ) :
    ∀ᶠ y in 𝓝 z.val, ρ i j y * D.correction ρ a u j y -
      D.correction ρ a u i y = -a i j y := by
  have h (b : S) : ∀ᶠ y in 𝓝 z.val,
      ρ i j y * (residual ρ a u j (D.index b) y * D.alpha b y) -
        residual ρ a u i (D.index b) y * D.alpha b y =
        (-residual ρ a u i j y) * D.alpha b y := by
    by_cases hb : z ∈ P.U (D.index b)
    · filter_upwards [he (D.index b) hb,hρ.chain hi hj hb] with y hd hc
      simp only [Patches.residual,← hc]
      unfold delta at hd
      linear_combination D.alpha b y * hd
    filter_upwards [D.near_zero hb] with y hy
    simp only [hy,mul_zero,sub_zero]
  filter_upwards [(eventually_all_finite D.labels.finite_toSet).mpr (fun b _ => h b),
    D.near_total z] with y hy hn
  have hD : ρ i j y * D.error ρ a u j y - D.error ρ a u i y =
      -residual ρ a u i j y := by
    unfold error
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl hy).trans ?_
    rw [← Finset.mul_sum,D.sum_one hn,mul_one]
  unfold Patches.residual at hD
  unfold correction
  linear_combination hD

theorem section_agrees (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) (u : J → X → ℂ) :
    ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
      weight t m i j y * D.sectionVal t m u j y = D.sectionVal t m u i y := by
  have h := D.transported (a := edge P t m) (unitary ht m) hi hj
    (fun _ hl => delta_zero hm ht ho hi hj hl) u
  filter_upwards [edge_formula hm ho hi hj,h] with y e g hn
  unfold sectionVal
  linear_combination g - e hn

theorem norm_agrees (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) (u : J → X → ℂ) :
    ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
      ‖D.sectionVal t m u i y‖ = ‖D.sectionVal t m u j y‖ := by
  have h := unitary ht m
  have hn : ‖weight t m i j z.val‖ = 1 := h.flat.unit i j z hi hj
  filter_upwards [D.section_agrees hm ht ho hi hj u,h.constant i j z hi hj] with y e f hw
  rw [← e hw,norm_mul,f,hn,one_mul]

end Windows

end ANNS.ChapterIII.UedaLevi
