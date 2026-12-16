module

public import Oka.PrimitiveModel

/-! The primitive equation cuts out the whole image germ. Interpolation reduces analytic equations to polynomial ones. -/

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

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem Dominant.graph_center (h : Dominant π Z a) (t : V → ℂ) :
    graph π t a = (0,t a) := Prod.ext h.center rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem Dominant.graph_tendsto (h : Dominant π Z a) (ht : AnalyticAt ℂ t a) :
    Tendsto (graph π t) (𝓝 a) (𝓝 (0,t a)) := by
  rw [← h.graph_center]
  exact (h.graph_hol ht).continuousAt

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem Dominant.graph_small (h : Dominant π Z a) (t : V → ℂ) :
    Concentrated (graph π t) Z (0,t a) a := by
  intro F hF
  have hπ : Tendsto Prod.fst (𝓝 ((0 : B),t a)) (𝓝 (0 : B)) := continuous_fst.continuousAt
  filter_upwards [hπ.eventually (h.small hF)] with w hw z hz
  exact hw z ⟨hz.1,congrArg Prod.fst hz.2⟩

omit [FiniteDimensional ℂ V] in
theorem PrimitiveModel.vanish (M : PrimitiveModel π Z a t c) (h : Dominant π Z a)
    {F : B × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,t a))
    (he : ∀ᶠ z in 𝓝 a, z ∈ Z → F (graph π t z) = 0) :
    ∀ᶠ w in 𝓝 ((0 : B),t a), w ∈ hypersurface c → F w = 0 := by
  obtain ⟨r,hr,hre⟩ := interpolate_germs M.cover.coeff M.cover.top {t a}
    (finite_singleton _) (fun _ => F) (by rintro y (rfl : y = _); exact hF)
  have hg := hre _ (mem_singleton _)
  have hp := M.test r hr (by
    filter_upwards [he,M.contains,(h.graph_tendsto M.hol).eventually hg] with z hz hc he' hZ
    exact (he' (hc hZ)).trans (hz hZ))
  have hπ : Tendsto Prod.fst (𝓝 ((0 : B),t a)) (𝓝 (0 : B)) := continuous_fst.continuousAt
  filter_upwards [hg,hπ.eventually hp] with w hw hw' hZ
  rw [← hw hZ]
  obtain ⟨Q,hQ⟩ := hw'
  change (family r w.1).eval w.2 = 0
  rw [hQ,eval_mul,show (family c w.1).eval w.2 = 0 from hZ,zero_mul]

theorem PrimitiveModel.image (M : PrimitiveModel π Z a t c) (h : Dominant π Z a) :
    ∀ᶠ w in 𝓝 ((0 : B),t a), w ∈ graph π t '' Z ↔ w ∈ hypersurface c := by
  obtain ⟨m,F,hF,he⟩ := local_image (h.graph_small t) (h.graph_center t)
    h.space (h.graph_hol M.hol)
  have hv (i) := M.vanish h (hF i) (by
    filter_upwards [(h.graph_tendsto M.hol).eventually he] with z hz hs
    exact hz.mp ⟨z,hs,rfl⟩ i)
  filter_upwards [he,Filter.eventually_all.mpr hv,h.graph_small t M.contains] with w hw hew hz
  constructor
  · rintro ⟨z,hs,rfl⟩
    exact hz z ⟨hs,rfl⟩ hs
  · exact fun hs => hw.mpr fun i => hew i hs

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem nonzero_rep {d : HolGerm B} (hd : d ≠ 0) :
    ∃ᶠ x in 𝓝 (0 : B), d.representative x ≠ 0 := by
  by_contra! hz
  exact hd ((ofFun_rep d).symm.trans ((germ_zero_iff d.representative_analytic).mpr hz))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] in
theorem common_exception {I : Type} [Fintype I] (F : I → HolGerm B) (hf : ∀ i, F i ≠ 0) :
    ∃ d : HolGerm B, d ≠ 0 ∧ ∀ᶠ x in 𝓝 (0 : B), d.representative x ≠ 0 →
      ∀ i, (F i).representative x ≠ 0 := by
  let d := ∏ i, F i
  have he : d.representative =ᶠ[𝓝 (0 : B)] (fun x => ∏ i, (F i).representative x) := by
    apply Germ.coe_eq.mp
    rw [d.representative_germ, show d.val = ∏ i, (F i).val from
      map_prod (holSubring B).subtype _ _]
    have e : (fun x => ∏ i, (F i).representative x) = ∏ i, (F i).representative := by
      funext x
      simp only [Finset.prod_apply]
    rw [e]
    change _ = Germ.coeRingHom _ (∏ i, (F i).representative)
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => (F i).representative_germ.symm)
  refine ⟨d,Finset.prod_ne_zero_iff.mpr fun i _ => hf i,?_⟩
  filter_upwards [he] with x hx hn i
  rw [hx] at hn
  exact Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)

end Oka.Third
