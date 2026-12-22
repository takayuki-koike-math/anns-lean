module

public import ANNS.ChapterIII.PoleLeadingTerm

/-! # ANNS (363). The flat cocycle of normal poles -/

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
open Atlas Filter
open Set hiding center
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}

/-- The unitary transition of w^(-m). -/
def weight (t : J → J → X → ℂ) (m : ℕ) (i j : J) (x : X) : ℂ :=
  principal m (t i j x)

def edge (t : J → J → X → ℂ) (m : ℕ) (i j : J) (x : X) : ℂ :=
  regularPart m (P.w i x) (leading P t m i j x)

theorem principal_mul (m : ℕ) (a b : ℂ) :
    principal m (a*b) = principal m a * principal m b := by
  simp only [principal,mul_pow,mul_inv]

variable {P}

theorem unitary (ht : P.Unitary t) (m : ℕ) : P.Unitary (weight t m) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j z hi hj
    have he : ‖t i j z.val‖ = 1 := ht.flat.unit i j z hi hj
    simp only [center,weight,principal,norm_inv,norm_pow,he,one_pow,inv_one]
  · intro i j z hi hj
    exact (ht.flat.constant i j z hi hj).mono fun _ e => congrArg (principal m) e
  · intro i j l z hi hj hl
    have he : t i j z.val * t j l z.val = t i l z.val := ht.flat.chain i j l z hi hj hl
    simp only [center,weight,← principal_mul,he]
  · intro i j z hi hj
    exact (ht.constant i j z hi hj).mono fun _ e => congrArg (principal m) e

theorem edge_good (hm : 0 < m) (ho : P.Order t m) : P.Hol (edge P t m) :=
  fun _ _ _ hi hj => regular_good hm (P.good_w hi) (leading_spec ho hi hj).1 (P.zero hi)

theorem edge_center (hm : 0 < m) (t : J → J → X → ℂ)
    (hi : z ∈ P.U i) (j : J) :
    edge P t m i j z.val = -(m:ℂ)*leading P t m i j z.val := by
  rw [edge,P.zero hi,regular_zero hm]

theorem edge_formula (hm : 0 < m) (ho : P.Order t m) (hi : z ∈ P.U i)
    (hj : z ∈ P.U j) :
    ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
      edge P t m i j y = weight t m i j y * principal m (P.w j y) - principal m (P.w i y) := by
  filter_upwards [(leading_spec ho hi hj).2,ratio_near hm ho hi hj] with y he hr hn
  rw [edge,regular_eq he hn hr,principal_mul]
  rfl

theorem eq_zero_iff (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
    ∀ᶠ y in 𝓝 z.val, P.w i y = 0 ↔ P.w j y = 0 := by
  filter_upwards [(leading_spec ho hi hj).2,ratio_near hm ho hi hj,ht.inverse_near hi hj]
    with y he hr hn
  have h := congrArg (fun u : ℂ => u = 0) (ratio_eq he)
  simpa only [mul_eq_zero,hr,hn,or_false,false_or] using (iff_of_eq h).symm

theorem delta_zero (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (hj : z ∈ P.U j) {l : J} (hl : z ∈ P.U l) :
    ∀ᶠ x in 𝓝 z.val, delta (weight t m) (edge P t m) i j l x = 0 := by
  have hr := unitary ht m
  have hd := (edge_good hm ho).delta_good hr hi hj hl
  have he : ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
      delta (weight t m) (edge P t m) i j l y = 0 := by
    filter_upwards [edge_formula hm ho hi hj,edge_formula hm ho hj hl,edge_formula hm ho hi hl,
      eq_zero_iff hm ht ho hi hj,hr.chain hi hj hl] with y e f g h s hn
    rw [delta,e hn,f (mt h.mpr hn),g hn,← s]
    ring
  have hx : z.val ∈ (P.frame i).domain := P.inside i hi
  filter_upwards [hd.near,(P.frame i).domain.isOpen.eventually_mem hx,he.eventually_nhds]
    with y hy hD he'
  exact on_dense P hD hy.continuousAt (g := fun _ => 0) continuousAt_const he'

theorem edge_closed (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m) (k : ℕ) :
    P.Through (weight t m) (edge P t m) k := by
  intro i j l z hi hj hl
  exact DvdAt.of_zero _ _ _ (delta_zero hm ht ho hi hj hl)

end ANNS.ChapterIII.UedaLevi
