module

public import ANNS.ChapterIII.PoleFactorization

/-! # ANNS V.4.6. Holomorphic normal leading coefficients -/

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

/-- An identity valid away from the center extends across the center by
uniqueness, even for an identity between continuous functions. -/
theorem on_dense {f g : X → ℂ} (hx : x ∈ (P.frame i).domain)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (e : ∀ᶠ y in 𝓝 x, P.w i y ≠ 0 → f y = g y) : f x = g x := by
  by_contra h
  have hn := (hf.tendsto.prodMk_nhds hg.tendsto).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem
      (show (f x,g x) ∈ {v : ℂ × ℂ | v.1 ≠ v.2} from h))
  exact P.often_ne hx ((e.and hn).mono fun _ t hne => t.2 (t.1 hne))

def difference (t : J → J → X → ℂ) (i j : J) (x : X) : ℂ :=
  t i j x * P.w j x - P.w i x

def leading (t : J → J → X → ℂ) (m : ℕ) (i j : J) (x : X) : ℂ :=
  if h : ∃ d : X → ℂ, A.Good d x ∧ ∀ᶠ y in 𝓝 x,
      difference P t i j y = P.w i y^(m+1)*d y
  then h.choose x else 0

variable {P}

theorem leading_eq {d : X → ℂ} (hx : x ∈ (P.frame i).domain)
    (hd : A.Good d x) (e : ∀ᶠ y in 𝓝 x,
      difference P t i j y = P.w i y^(m+1)*d y) :
    leading P t m i j x = d x := by
  have h : ∃ g : X → ℂ, A.Good g x ∧ ∀ᶠ y in 𝓝 x,
      difference P t i j y = P.w i y^(m+1)*g y := ⟨d,hd,e⟩
  rw [leading,dite_eq_left h]
  apply on_dense P hx h.choose_spec.1.continuousAt hd.continuousAt
  filter_upwards [h.choose_spec.2,e] with y hu hv hn
  exact mul_left_cancel₀ (pow_ne_zero _ hn) (hu.symm.trans hv)

theorem leading_spec (ho : P.Order t m) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    A.Good (leading P t m i j) z.val ∧ ∀ᶠ y in 𝓝 z.val,
      t i j y * P.w j y - P.w i y = P.w i y^(m+1)*leading P t m i j y := by
  obtain ⟨d,hd,e⟩ := ho i j z hi hj
  have hx : z.val ∈ (P.frame i).domain := P.inside i hi
  have h : d =ᶠ[𝓝 z.val] leading P t m i j := by
    filter_upwards [(P.frame i).domain.isOpen.eventually_mem hx,hd.near,e.eventually_nhds]
      with y hy hg he
    exact (leading_eq hy hg he).symm
  exact ⟨hd.congr h,(e.and h).mono fun y hy => by rw [hy.1,hy.2]⟩

theorem ratio_near (hm : 0 < m) (ho : P.Order t m)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ y in 𝓝 z.val, ratio m (P.w i y) (leading P t m i j y) ≠ 0 := by
  apply (ratio_good (P.good_w hi) (leading_spec ho hi hj).1 m).continuousAt.eventually_ne
  rw [P.zero hi,ratio_zero hm]
  exact one_ne_zero

end ANNS.ChapterIII.UedaLevi
