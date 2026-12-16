module

public import Oka.Prelim

@[expose] public section
noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! The ring of convergent function germs at the origin, and germs recentered by
translation. The domain argument uses uniqueness on an open ball. -/
def holSubring (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Subring (Germ (𝓝 (0 : V)) ℂ) where
  carrier := {u | ∃ f : V → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : V)) ℂ) = u}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro a ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

abbrev HolGerm (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] := ↥(holSubring V)
namespace HolGerm

def ofFun (f : V → ℂ) (hf : AnalyticAt ℂ f 0) : (HolGerm V) :=
  ⟨f, f, hf, rfl⟩

def representative (a : (HolGerm V)) : V → ℂ := Classical.choose a.property
theorem representative_analytic (a : (HolGerm V)) : AnalyticAt ℂ a.representative 0 :=
  (Classical.choose_spec a.property).1
theorem representative_germ (a : (HolGerm V)) :
    (a.representative : Germ (𝓝 (0 : V)) ℂ) = a.val := (Classical.choose_spec a.property).2

def value : (HolGerm V) →+* ℂ := Germ.valueRingHom.comp (holSubring V).subtype

@[simp] theorem value_ofFun (f : V → ℂ) (hf : AnalyticAt ℂ f 0) :
    value (ofFun f hf) = f 0 := rfl

theorem isUnit_of_value_ne_zero (a : (HolGerm V)) (ha : value a ≠ 0) : IsUnit a := by
  have hv : a.representative 0 ≠ 0 := by
    have he : value a = a.representative 0 := congrArg Germ.value a.representative_germ.symm
    rwa [he] at ha
  let b := ofFun (fun z => (a.representative z)⁻¹) (a.representative_analytic.inv hv)
  refine isUnit_iff_exists_inv.mpr ⟨b, ?_⟩
  apply Subtype.ext
  change a.val * ((fun z => (a.representative z)⁻¹) : Germ (𝓝 (0 : V)) ℂ) = 1
  rw [← a.representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [a.representative_analytic.continuousAt.eventually_ne hv] with z hz
  exact mul_inv_cancel₀ hz

instance : Nontrivial (HolGerm V) := value.domain_nontrivial

instance : NoZeroDivisors (HolGerm V) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    have hfg : ∀ᶠ z in 𝓝 (0 : V), f z * g z = 0 := by
      apply Germ.coe_eq.mp
      change (f : Germ (𝓝 (0 : V)) ℂ) * (g : Germ (𝓝 (0 : V)) ℂ) = 0
      rw [he, hge]
      exact congrArg Subtype.val hab
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hfg))
    obtain ⟨z, hz, hfn⟩ : ∃ z ∈ ball (0 : V) r, f z ≠ 0 := by
      by_contra! h
      apply ha
      apply Subtype.ext
      rw [← he]
      exact Germ.coe_eq.mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) h)
    have hgz : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz, (hball z hz).1.continuousAt.eventually_ne hfn] with w hw hfw
      exact (mul_eq_zero.mp (hball w hw).2.2).resolve_left hfw
    have hzero := (show AnalyticOnNhd ℂ g (ball (0 : V) r) from
      fun w hw => (hball w hw).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : V) r).isPreconnected hz hgz
    apply Subtype.ext
    rw [← hge]
    exact Germ.coe_eq.mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) hzero)

instance : IsDomain (HolGerm V) := NoZeroDivisors.to_isDomain _

theorem isUnit_iff_value_ne_zero (a : (HolGerm V)) : IsUnit a ↔ value a ≠ 0 :=
  ⟨fun h => (h.map value).ne_zero, isUnit_of_value_ne_zero a⟩


end HolGerm

def germAt (f : V → ℂ) (p : V) (hf : AnalyticAt ℂ f p) : (HolGerm V) :=
  HolGerm.ofFun (fun z => f (z + p))
    (hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p))

@[simp] theorem germAt_value (f : V → ℂ) (p : V) (hf : AnalyticAt ℂ f p) :
    HolGerm.value (germAt f p hf) = f p := by
  simp [germAt]

theorem germAt_congr {f g : V → ℂ} {p : V}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (he : f =ᶠ[𝓝 p] g) :
    germAt f p hf = germAt g p hg := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact he.comp_tendsto (by simpa only [id_eq, zero_add] using
    (continuousAt_id.add_const p).tendsto (x := (0 : V)))

@[simp] theorem germAt_zero_center (f : V → ℂ) (hf : AnalyticAt ℂ f 0) :
    germAt f 0 hf = HolGerm.ofFun f hf := by
  apply Subtype.ext
  simp only [germAt, add_zero]

@[simp] theorem germAt_mul (f g : V → ℂ) (p : V)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    germAt (fun z => f z * g z) p (hf.mul hg) =
      germAt f p hf * germAt g p hg := rfl

theorem germAt_sum {ι : Type} [Fintype ι] (f : ι → V → ℂ) (p : V)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) (hs : AnalyticAt ℂ (fun z => ∑ i, f i z) p) :
    germAt (fun z => ∑ i, f i z) p hs = ∑ i, germAt (f i) p (hf i) := by
  apply Subtype.ext
  rw [show (∑ i, germAt (f i) p (hf i)).val =
    ∑ i, (germAt (f i) p (hf i)).val from
      map_sum (holSubring V).subtype _ _]
  change Germ.coeRingHom (𝓝 (0 : V)) (fun z => ∑ i, f i (z + p)) =
    ∑ i, Germ.coeRingHom (𝓝 (0 : V)) (fun z => f i (z + p))
  have he : (fun z => ∑ i, f i (z + p)) = ∑ i, (fun z => f i (z + p)) := by
    funext z; simp only [Finset.sum_apply]
  rw [he, map_sum]


end Oka
