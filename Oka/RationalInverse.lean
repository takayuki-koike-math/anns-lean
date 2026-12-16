module

public import Oka.PrimitiveImage

/-! Clearing the denominators of all coordinates gives a holomorphic inverse off one divisor. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
variable {d : B → ℂ} {J : B × ℂ → V}

def patch (π : V → B) (Z : Set V) (d : B → ℂ) := {z | z ∈ Z ∧ d (π z) ≠ 0}

structure Chart (π : V → B) (Z : Set V) (a : V) (t : V → ℂ)
    (c : Fin (n+1) → B → ℂ) (d : B → ℂ) (J : B × ℂ → V) : Prop where
  dom : Dominant π Z a
  model : PrimitiveModel π Z a t c
  cover : SimpleCover c d 0
  inverse : ∀ᶠ w in 𝓝 ((0 : B),t a), d w.1 ≠ 0 → AnalyticAt ℂ J w
  left : ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → J (graph π t z) = z

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem product_near (p q : HolGerm B) :
    ∀ᶠ x in 𝓝 (0 : B), (p*q).representative x ≠ 0 →
      p.representative x ≠ 0 ∧ q.representative x ≠ 0 := by
  have he : (p*q).representative =ᶠ[𝓝 (0 : B)] p.representative * q.representative := by
    apply Germ.coe_eq.mp
    rw [representative_germ,Germ.coe_mul,representative_germ,representative_germ]
    rfl
  filter_upwards [he] with x hx hn
  rw [hx,Pi.mul_apply] at hn
  exact mul_ne_zero_iff.mp hn

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem SimpleCover.shrink (h : SimpleCover c (branch c) 0) {r : HolGerm B} (hr : r ≠ 0) :
    ∃ d : B → ℂ, SimpleCover c d 0 ∧
      ∀ᶠ x in 𝓝 (0 : B), d x ≠ 0 → r.representative x ≠ 0 := by
  let b := ofFun (branch c) h.analytic
  have hb : b ≠ 0 := fun he => h.nz (((germ_zero_iff h.analytic).mp he).mono
    (fun _ hz hn => hn hz))
  have he : b.representative =ᶠ[𝓝 (0 : B)] branch c := Germ.coe_eq.mp b.representative_germ
  refine ⟨_,⟨h.pos,h.top,h.coeff,(b*r).representative_analytic,
    nonzero_rep (mul_ne_zero hb hr),?_⟩,?_⟩
  · filter_upwards [product_near b r,he] with x hx h' hn
    rw [← h']
    exact (hx hn).1
  · exact (product_near b r).mono fun _ h' hn => (h' hn).2

omit [FiniteDimensional ℂ B] in
theorem PrimitiveModel.chart (M : PrimitiveModel π Z a t c) (h : Dominant π Z a)
    {r : HolGerm B} (hr : r ≠ 0) :
    ∃ d J, Chart π Z a t c d J ∧ ∀ᶠ x in 𝓝 (0 : B), d x ≠ 0 → r.representative x ≠ 0 := by
  let L := Module.finBasis ℂ V
  have hL (i) : AnalyticAt ℂ (L.coord i) a :=
    (LinearMap.toContinuousLinearMap (L.coord i)).analyticAt _
  choose b A hb hA he using fun i => M.rational _ (hL i)
  obtain ⟨u,hu,hue⟩ := common_exception b hb
  obtain ⟨d,hd,hde⟩ := M.cover.shrink (mul_ne_zero hr hu)
  have hB : ∀ᶠ x in 𝓝 (0 : B), d x ≠ 0 → ∀ i, (b i).representative x ≠ 0 := by
    filter_upwards [hde,product_near r u,hue] with x hx hm h' hn using h' (hm (hx hn)).2
  let g := fun i (w : B × ℂ) => A i w / (b i).representative w.1
  let K := fun i w => g i w • L i
  let J := ∑ i, K i
  refine ⟨d,J,⟨h,M,hd,?_,?_⟩,?_⟩
  · have hπ : Tendsto Prod.fst (𝓝 ((0 : B),t a)) (𝓝 (0 : B)) := continuous_fst.continuousAt
    filter_upwards [hπ.eventually hB,Filter.eventually_all.mpr fun i => (hA i).eventually_analyticAt,
      hπ.eventually (Filter.eventually_all.mpr fun i =>
        (b i).representative_analytic.eventually_analyticAt)] with w hw ha hc hn
    apply Finset.analyticAt_sum
    intro i _
    exact ((ha i).div ((hc i).comp_of_eq analyticAt_fst rfl) (hw hn i)).smul analyticAt_const
  · have ht := h.hol.continuousAt.tendsto
    rw [h.center] at ht
    filter_upwards [ht.eventually hB,Filter.eventually_all.mpr he] with z hz hze hs
    rw [show J = ∑ i, K i from rfl,Finset.sum_apply]
    refine Eq.trans ?_ (L.sum_repr z)
    apply Finset.sum_congr rfl
    intro i _
    change (A i (graph π t z) / (b i).representative (π z)) • L i = _
    rw [← hze i hs.1,mul_div_cancel_left₀ _ (hz hs.2 i),Module.Basis.coord_apply]
  · filter_upwards [hde,product_near r u] with x hx hm hn using (hm (hx hn)).1

end Oka.Third
