module

public import Oka.ReducedEquation
public import Oka.Polydisc

/-! Oka II propagates the reduced local equation. Cohomology of hypersurface ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
open AnalyticSheaf
variable {Z : Set V} {p : V} {d g : V → ℂ}


omit [FiniteDimensional ℂ V] in
theorem nz_domain (hg : AnalyticOnNhd ℂ g D) (hc : IsPreconnected (D : Set V))
    (h : ∃ x ∈ D, g x ≠ 0) (x : V) (hx : x ∈ D) : germAt g x (hg x hx) ≠ 0 := by
  intro he
  obtain ⟨y,hy,hn⟩ := h
  exact hn (hg.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℂ))) hc hx ((zero_germ _).mp he) hy)

omit [FiniteDimensional ℂ V] in
theorem nz_near (hd : AnalyticAt ℂ d p) (hn : germAt d p hd ≠ 0) :
    ∀ᶠ x in 𝓝 p, ∃ h : AnalyticAt ℂ d x, germAt d x h ≠ 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hd.eventually_analyticAt
  let U : Opens V := ⟨Metric.ball p r,Metric.isOpen_ball⟩
  have h' : ∃ x ∈ U, d x ≠ 0 := by
    by_contra! he
    apply hn
    exact (zero_germ _).mpr (Filter.mem_of_superset (Metric.ball_mem_nhds p hr) he)
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx
  exact ⟨h x hx,nz_domain (D := U) h (convex_ball _ _).isPreconnected h' x hx⟩

theorem EquationAt.near (h : EquationAt Z d p) (hz : Second.AnalyticSetAt Z p) :
    ∀ᶠ q in 𝓝 p, EquationAt Z d q := by
  obtain ⟨n,f,hf,hv,he⟩ := Second.okaII V Z p hz
  have hb (i : Fin n) := h.div (f i) (hf i)
    (hv.mono (fun _ hy hy' => hy hy' i))
  choose b ha hc using hb
  have he' : ∀ᶠ x in 𝓝 p, ∀ i, f i x = d x * b i x := eventually_all.mpr hc
  filter_upwards [nz_near h.hol h.nz,he,he'.eventually_nhds,
    eventually_all.mpr (fun i => (ha i).eventually_analyticAt),
    (show ∀ᶠ y in 𝓝 p, y ∈ Z → d y = 0 from h.zero).eventually_nhds]
    with q hq hgen hg hba hzq
  obtain ⟨hd,hn⟩ := hq
  refine ⟨hd,hn,hzq,fun u hu huv => ?_⟩
  obtain ⟨c,hc',he''⟩ := hgen u hu huv
  refine ⟨fun x => ∑ i, c i x * b i x,
    Second.analytic_sum _ (fun i x => c i x * b i x) (fun i _ => (hc' i).mul (hba i)),?_⟩
  filter_upwards [he'',hg] with y hy hy'
  rw [hy,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [hy' i,mul_left_comm])

/-- A local defining equation need not be square-free or define a smooth locus. -/
def Hypersurface (D : Opens V) (Z : Set V) :=
  ∀ p ∈ D, ∃ (g : V → ℂ) (h : AnalyticAt ℂ g p),
    germAt g p h ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ Z ↔ g x = 0

theorem Hypersurface.locallyPrincipal (h : Hypersurface D Z) : LocallyPrincipal D Z := by
  intro p hp
  obtain ⟨g,hg,hn,he⟩ := h p hp
  obtain ⟨d,hd⟩ := reduced_at hg hn
  have hz : Second.AnalyticSetAt Z p :=
    ⟨1,fun _ => g,fun _ => hg,by simpa only [forall_const] using he⟩
  refine ⟨d,EquationAt.near ⟨hd.hol,hd.nz,?_,?_⟩ hz⟩
  · filter_upwards [he,hd.zero] with y hy hy' h using hy' (hy.mp h)
  · intro f hf hv
    apply hd.div f hf
    filter_upwards [he,hv] with y hy hy' h using hy' (hy.mpr h)

theorem hypersurface_vanishing (E : Exhaustion R D) (Z : Set D)
    (h : Hypersurface D (ambientSubset D Z)) (n : ℕ) : Subsingleton ((I D Z).H (n+1)) :=
  locallyPrincipal_vanishing E Z h.locallyPrincipal n

def zeros (D : Opens V) (g : V → ℂ) : Set D := {x | g x = 0}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem ambient_zeros (D : Opens V) (g : V → ℂ) :
    ambientSubset D (zeros D g) = {x | x ∈ D ∧ g x = 0} := by
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,
    fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩

theorem zeros_principal (R : Axes V) (hc : IsPreconnected (D : Set V))
    (hg : AnalyticOnNhd ℂ g D) : PrincipalBricks R D (ambientSubset D (zeros D g)) := by
  rw [ambient_zeros]
  by_cases h : ∃ x ∈ D, g x ≠ 0
  · apply LocallyPrincipal.principal
    apply Hypersurface.locallyPrincipal
    intro x hx
    refine ⟨g,hg x hx,nz_domain hg hc h x hx,?_⟩
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact and_iff_right hy
  · push Not at h
    intro _ hK
    refine ⟨fun _ => 0,analyticOnNhd_const,fun _ _ => Eventually.of_forall (fun _ _ => rfl),
      fun A ha f _ hz => ⟨fun _ => 0,analyticOnNhd_const,fun x hx => ?_⟩⟩
    filter_upwards [D.isOpen.mem_nhds (hK (ha hx)),hz x hx] with y hy hy'
    exact (hy' ⟨hy,h y hy⟩).trans (zero_mul _).symm

theorem zeros_vanishing (E : Exhaustion R D) (hc : IsPreconnected (D : Set V))
    (hg : AnalyticOnNhd ℂ g D) (n : ℕ) : Subsingleton ((I D (zeros D g)).H (n+1)) :=
  ideal_vanishing E _ (zeros_principal R hc hg) n

end Oka.Cartan
