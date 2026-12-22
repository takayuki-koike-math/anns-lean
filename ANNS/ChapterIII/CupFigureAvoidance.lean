module

public import ANNS.ChapterIII.CupFigure

/-! # Uniform avoidance of finitely many tangent figures on a compact retract -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.IntersectionCup.Figure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Avoidance

theorem compact_uniform {α β : Type} [TopologicalSpace α] {K : Set α}
    (hk : IsCompact K) {F : Filter β} {P : α → β → Prop}
    (h : ∀ a ∈ K, ∀ᶠ q : α × β in 𝓝 a ×ˢ F,P q.1 q.2) :
    ∀ᶠ t in F, ∀ a ∈ K,P a t := by
  have loc (x : K) : ∃ W : Set α, IsOpen W ∧ x.val ∈ W ∧ ∀ᶠ t in F, ∀ y ∈ W,P y t := by
    obtain ⟨V,hV,T,hT,hVT⟩ := Filter.mem_prod_iff.mp (h x x.property)
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hV
    refine ⟨W,ho,hx,?_⟩
    filter_upwards [hT] with t ht
    exact fun y hy => hVT (show (y,t) ∈ V ×ˢ T from ⟨hw hy,ht⟩)
  choose W ho hw ht using loc
  have hcov : K ⊆ ⋃ i,W i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover W ho hcov
  filter_upwards [S.eventually_all.mpr (fun i _ => ht i)] with t h' y hy
  obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.mp (hS hy)
  exact h' i hi y hw'

theorem scaled_limit {α : Type} {F : Filter α} {y : α → E} {ε : α → ℝ}
    {G : E → E} {D : E →L[ℝ] E} {x : E} (h : HasStrictFDerivAt G D x)
    (hy : Tendsto y F (𝓝 x)) (ht : Tendsto ε F (𝓝[>] 0)) (v : E) :
    Tendsto (fun a => (ε a)⁻¹ • (G (y a + ε a • v) - G (y a))) F (𝓝 (D v)) := by
  have h2 := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun a => y a + ε a • v) F (𝓝 x) := by
    simpa using hy.add (h2.smul (tendsto_const_nhds (x:=v)))
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let c := r / (‖v‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  have hv : c * ‖v‖ < r := by
    calc
      _ < c * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hc
      _ = _ := div_mul_cancel₀ r (by positivity)
  filter_upwards [ht.eventually eventually_mem_nhdsWithin,
    (hu.prodMk_nhds hy).eventually (h.isLittleO.bound hc)] with a ha hb
  have hq : 0 < ε a := ha
  change ‖G (y a + ε a • v) - G (y a) - D (y a + ε a • v - y a)‖ ≤
    c * ‖y a + ε a • v - y a‖ at hb
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hq] at hb
  have he : (ε a)⁻¹ • (G (y a + ε a • v) - G (y a)) - D v =
      (ε a)⁻¹ • (G (y a + ε a • v) - G (y a) - ε a • D v) := by
    conv_rhs => rw [smul_sub,inv_smul_smul₀ hq.ne']
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq)]
  calc
    _ ≤ (ε a)⁻¹ * (c * (ε a * ‖v‖)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖v‖ := by field_simp
    _ < r := hv

variable [FiniteDimensional ℝ E] {S : Set E} {G : E → E}

abbrev Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : ℕ) :=
  Fin B → Ambient E →L[ℝ] ℝ

variable {B : ℕ}

def parameters (S : Set E) (G : E → E) (B : ℕ) : Set (S × Family E B) :=
  {q | ∀ i, ‖q.2 i‖ = 1 ∧ Adapted (fderiv ℝ G q.1) (q.2 i)}

theorem compact_parameters (hS : IsCompact S) (hG : ∀ x ∈ S, ContDiffAt ℝ ∞ G x) (B : ℕ) :
    IsCompact (parameters S G B) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : Continuous (fun x : S => fderiv ℝ G x.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fderiv ℝ G) S from fun x hx =>
        ((hG x hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  let _ : ProperSpace (Ambient E →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (Ambient E →L[ℝ] ℝ)
  let T := (Set.univ : Set S) ×ˢ
    (Set.univ.pi fun _ : Fin B => Metric.sphere (0 : Ambient E →L[ℝ] ℝ) 1)
  have hT : IsCompact T := isCompact_univ.prod
    (isCompact_univ_pi (fun _ => isCompact_sphere _ _))
  let C (i : Fin B) (c : ℝ) (z : E) (d : ℝ) := Set.ofPred fun q : S × Family E B =>
    q.2 i (c,z,d) = q.2 i (c,fderiv ℝ G q.1.val z,d)
  have hC (i : Fin B) (c : ℝ) (z : E) (d : ℝ) : IsClosed (C i c z d) := by
    have h : Continuous (fun q : S × Family E B => fderiv ℝ G q.1.val) := hc.comp continuous_fst
    apply isClosed_eq <;> fun_prop
  have he : parameters S G B = T ∩ ⋂ i,⋂ c,⋂ z,⋂ d,C i c z d := by
    ext q
    simp only [parameters,T,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,Set.mem_pi,
      forall_true_left,Metric.mem_sphere,Set.mem_inter_iff,Set.mem_iInter,
      true_and,forall_and,Adapted,C]
    have he (i : Fin B) : dist (q.2 i) 0 = ‖q.2 i‖ := dist_zero_right (q.2 i)
    simp only [he]
  rw [he]
  exact hT.inter_right (isClosed_iInter fun i => isClosed_iInter fun c =>
    isClosed_iInter fun z => isClosed_iInter fun d => hC i c z d)


def good (S : Set E) (x : E) (L : Family E B) (δ ε : ℝ) : Prop :=
  ∃ y ∈ S, dist x y ≤ ε/4 ∧ ∀ j, δ ≤ |L j (lift (ε⁻¹ • (y-x)))|

theorem near_parameters (hG : ∀ x ∈ S, ContDiffAt ℝ ∞ G x)
    (hfix : ∀ x ∈ S,G x = x) (hne : ∀ x ∈ S, ∀ᶠ y in 𝓝 x,G y ∈ S)
    (hp : ∀ x ∈ S, 0 < Module.finrank ℝ (LinearMap.range (fderiv ℝ G x).toLinearMap))
    (q : S × Family E B) (hq : q ∈ parameters S G B) :
    ∀ᶠ a : (S × Family E B) × ℝ × ℝ in 𝓝 q ×ˢ 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      good S a.1.1 a.1.2 a.2.1 a.2.2 := by
  let D := fderiv ℝ G q.1.val
  have hd : Dense {z : E | ∀ i,q.2 i (lift (D z)) ≠ 0} :=
    dense_all (fun _ => D) q.2 (fun _ => hp _ q.1.property)
      (fun i => (norm_pos_iff (a:=q.2 i)).mp ((hq i).1.symm ▸ zero_lt_one))
      (fun i => (hq i).2)
  have ho : IsOpen {z : E | ‖D z‖ < 1/4} := isOpen_lt D.continuous.norm continuous_const
  obtain ⟨v,hv,hv'⟩ := dense_iff_inter_open.mp hd _ ho ⟨0,by simp⟩
  let H := 𝓝 q ×ˢ (𝓝[>] (0:ℝ)) ×ˢ 𝓝[>] (0:ℝ)
  let X := (S × Family E B) × ℝ × ℝ
  have h1 : Tendsto (fun a : X => a.1) H (𝓝 q) := tendsto_fst
  have hx : Tendsto (fun a : X => a.1.1.val) H (𝓝 q.1.val) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp h1
  have ht : Tendsto (fun a : X => a.2.2) H (𝓝[>] 0) := tendsto_snd.comp tendsto_snd
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hδ : Tendsto (fun a : X => a.2.1) H (𝓝 0) :=
    (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
  let y : X → E := fun a => G (a.1.1.val + a.2.2 • v)
  let w : X → E := fun a => a.2.2⁻¹ • (y a - a.1.1.val)
  have hw : Tendsto w H (𝓝 (D v)) := by
    have hh := scaled_limit ((hG _ q.1.property).hasStrictFDerivAt_fderiv (by simp)) hx ht v
    exact hh.congr fun a => by simp only [w,y,hfix _ a.1.1.property]
  have hm : ∀ᶠ a in H,y a ∈ S := by
    have hu : Tendsto (fun a : X => a.1.1.val + a.2.2 • v) H (𝓝 q.1.val) := by
      simpa using hx.add (ht'.smul (tendsto_const_nhds (x:=v)))
    exact hu.eventually (hne _ q.1.property)
  have hL : ∀ᶠ a in H,∀ j, a.2.1 ≤ |a.1.2 j (lift (w a))| := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun z : (S × Family E B) × E => |z.1.2 j (lift z.2)|) := by
      unfold lift
      fun_prop
    have hj := hc.continuousAt.tendsto.comp (h1.prodMk_nhds hw)
    exact (hδ.eventually_lt hj (abs_pos.mpr (hv' j))).mono fun _ h => h.le
  filter_upwards [hm,hL,ht.eventually eventually_mem_nhdsWithin,
    hw.norm.eventually (gt_mem_nhds hv)] with a ha hL' ht0 hw'
  refine ⟨y a,ha,?_,hL'⟩
  have ht1 : 0 < a.2.2 := ht0
  have hw1 : ‖w a‖ < 1/4 := hw'
  rw [show w a = a.2.2⁻¹ • (y a - a.1.1.val) from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht1),inv_mul_lt_iff₀ ht1] at hw1
  rw [dist_comm,dist_eq_norm]
  exact le_of_lt (by linarith)

end Avoidance
open Avoidance

variable [FiniteDimensional ℝ E] {S : Set E} {G : E → E}

/-- There is a positive margin independent of both the center and the
family of at most B normalized figures, for all sufficiently small scales. -/
theorem uniform_avoidance (hS : IsCompact S) (hG : ∀ x ∈ S, ContDiffAt ℝ ∞ G x)
    (hfix : ∀ x ∈ S,G x = x) (hne : ∀ x ∈ S, ∀ᶠ y in 𝓝 x,G y ∈ S)
    (hp : ∀ x ∈ S, 0 < Module.finrank ℝ (LinearMap.range (fderiv ℝ G x).toLinearMap))
    (B : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ S,
      ∀ (J : Type) [Fintype J], Fintype.card J ≤ B → ∀ L : J → Ambient E →L[ℝ] ℝ,
      (∀ j, ‖L j‖ = 1 ∧ Adapted (fderiv ℝ G x) (L j)) →
        ∃ y ∈ S, dist x y ≤ ε/4 ∧ ∀ j, δ ≤ |L j (lift (ε⁻¹ • (y - x)))| := by
  have hv : ∀ᶠ u : ℝ × ℝ in 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ),
      ∀ q ∈ parameters S G B,good S q.1 q.2 u.1 u.2 :=
    compact_uniform (P:=fun q (u : ℝ × ℝ) => good S q.1 q.2 u.1 u.2)
      (compact_parameters hS hG B) (near_parameters hG hfix hne hp)
  obtain ⟨R,hR,T,hT,hr⟩ := Filter.mem_prod_iff.mp hv
  obtain ⟨δ,hδ,hδR⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and hR).exists
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hT,eventually_mem_nhdsWithin] with ε hε hε' x hx J fJ hc L hL
  by_cases hj : Nonempty J
  · let i : J ↪ Fin B := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hc)
    have hi : ∀ j, invFun i (i j) = j := leftInverse_invFun i.injective
    let q : S × Family E B := (⟨x,hx⟩,L ∘ invFun i)
    obtain ⟨y,hy,hxy,hz⟩ := hr (show (δ,ε) ∈ R ×ˢ T from ⟨hδR,hε⟩)
      q (show q ∈ parameters S G B from fun j => hL (invFun i j))
    exact ⟨y,hy,hxy,fun j => by simpa only [q,comp_apply,hi] using hz (i j)⟩
  · exact ⟨x,hx,by rw [dist_self]; exact div_nonneg (le_of_lt hε') (by norm_num),
      fun j => (hj ⟨j⟩).elim⟩

end ANNS.ChapterIII.IntersectionCup.Figure
