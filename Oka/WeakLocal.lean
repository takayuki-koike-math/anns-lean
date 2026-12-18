module

public import Oka.Denominator

/-! The ring of weak function germs as a finite algebra over the reduced local ring. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Z : Set V} {p : V} {f g d : V → ℂ}

def weakSubring (Z : Set V) (p : V) : Subring (Germ (𝓝[smooth Z] p) ℂ) where
  carrier := {u | ∃ f, WeakGerm (smooth Z) p f ∧ (f : Germ (𝓝[smooth Z] p) ℂ) = u}
  zero_mem' := ⟨fun _ => 0,weak_of_analytic _ analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,weak_of_analytic _ analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩

abbrev WeakLocal (Z : Set V) (p : V) := ↥(weakSubring Z p)

def weakClass (hf : WeakGerm (smooth Z) p f) : WeakLocal Z p := ⟨f,f,hf,rfl⟩

theorem weak_eq (hf : WeakGerm (smooth Z) p f) (hg : WeakGerm (smooth Z) p g) :
    weakClass hf = weakClass hg ↔ ∀ᶠ z in 𝓝 p, z ∈ smooth Z → f z = g z :=
  Subtype.ext_iff.trans (Germ.coe_eq.trans eventually_nhdsWithin_iff)

theorem weak_surj (u : WeakLocal Z p) :
    ∃ (f : V → ℂ) (hf : WeakGerm (smooth Z) p f), weakClass hf = u := by
  obtain ⟨f,hf,he⟩ := u.property
  exact ⟨f,hf,Subtype.ext he⟩

def ambientToWeak (Z : Set V) (p : V) : HolGerm V →+* WeakLocal Z p :=
  (onSubset (smooth Z) p).codRestrict (weakSubring Z p) fun u => by
    obtain ⟨f,hf,rfl⟩ := exists_germAt_representative u p
    exact ⟨f,weak_of_analytic _ hf,(onSubset_germ hf).symm⟩

def toWeak (Z : Set V) (p : V) : LocalRing Z p →+* WeakLocal Z p :=
  Ideal.Quotient.lift _ (ambientToWeak Z p) fun _ hu =>
    Subtype.ext (show onSubset (smooth Z) p _ = 0 from
      ideal_anti (S := smooth Z) (Eventually.of_forall fun _ hz => hz.1) hu)

instance weakAlgebra (Z : Set V) (p : V) : Algebra (LocalRing Z p) (WeakLocal Z p) :=
  (toWeak Z p).toAlgebra

theorem scalar_germ (Z : Set V) (hf : AnalyticAt ℂ f p) :
    algebraMap (LocalRing Z p) (WeakLocal Z p) (residue Z p (germAt f p hf)) =
      weakClass (weak_of_analytic (smooth Z) hf) :=
  Subtype.ext (onSubset_germ hf)

theorem weak_scalar_product (hf : WeakGerm (smooth Z) p f) (hd : AnalyticAt ℂ d p)
    (hg : AnalyticAt ℂ g p) :
    weakClass hf * algebraMap (LocalRing Z p) (WeakLocal Z p) (residue Z p (germAt d p hd)) =
      algebraMap (LocalRing Z p) (WeakLocal Z p) (residue Z p (germAt g p hg)) ↔
        ∀ᶠ z in 𝓝 p, z ∈ smooth Z → f z * d z = g z := by
  rw [scalar_germ,scalar_germ]
  exact weak_eq (hf.mul (weak_of_analytic _ hd)) _

variable [FiniteDimensional ℂ V]

theorem scalar_injective (hZ : AnalyticSetAt Z p) :
    Function.Injective (algebraMap (LocalRing Z p) (WeakLocal Z p)) := by
  intro u v
  obtain ⟨f,hf,rfl⟩ := residue_surj u
  obtain ⟨g,hg,rfl⟩ := residue_surj v
  rw [scalar_germ,scalar_germ,weak_eq,residue_eq]
  intro he
  filter_upwards [smooth_dense hZ,hf.eventually_analyticAt,hg.eventually_analyticAt,he.eventually_nhds]
    with q hq hqf hqg hqe hz
  exact dense_value (hq hz) hqf.continuousAt hqg.continuousAt hqe

theorem weak_finite (hZ : AnalyticSetAt Z p) : Module.Finite (LocalRing Z p) (WeakLocal Z p) := by
  obtain ⟨I,fi,G,hG,hgen⟩ := (okaIII hZ).1
  let F := fun i => weakClass (hG i)
  have hh : Submodule.span (LocalRing Z p) (range F) = ⊤ := by
    apply eq_top_iff.mpr
    intro u _
    obtain ⟨f,hf,rfl⟩ := weak_surj u
    obtain ⟨b,hb,he⟩ := hgen.self_of_nhds _ hf
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨fun i => residue Z p (germAt (b i) p (hb i)),?_⟩
    simp only [Algebra.smul_def,scalar_germ]
    apply Subtype.ext
    rw [show (∑ i, weakClass (weak_of_analytic (smooth Z) (hb i)) * F i).val =
        ∑ i, (weakClass (weak_of_analytic (smooth Z) (hb i)) * F i).val from
      map_sum (weakSubring Z p).subtype _ _]
    change (∑ i, Germ.coeRingHom (𝓝[smooth Z] p) (b i * G i)) = Germ.coeRingHom _ f
    rw [← map_sum]
    apply Germ.coe_eq.mpr
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [he] with z hz hs
    simp only [Finset.sum_apply,Pi.mul_apply,hz hs]
  exact Module.Finite.of_fg_top (hh ▸ Submodule.fg_span (R := LocalRing Z p) (finite_range F))

theorem weak_nz (hZ : AnalyticSetAt Z p) {r : LocalRing Z p}
    (hr : r ∈ nonZeroDivisors (LocalRing Z p)) :
    algebraMap (LocalRing Z p) (WeakLocal Z p) r ∈ nonZeroDivisors (WeakLocal Z p) := by
  obtain ⟨d,hd,rfl⟩ := residue_surj r
  obtain ⟨S,h,_⟩ := dense_patch hZ
  have h' := h.restrict hZ hd (dense_of_nz hZ hd hr)
  apply mem_nonZeroDivisors_iff_right.mpr
  intro u hu
  obtain ⟨f,hf,rfl⟩ := weak_surj u
  rw [scalar_germ] at hu
  have h0 : AnalyticAt ℂ (fun _ : V => (0 : ℂ)) p := analyticAt_const
  have he := (weak_eq (hf.mul (weak_of_analytic _ hd)) (weak_of_analytic _ h0)).mp hu
  apply (weak_eq hf (weak_of_analytic _ h0)).mpr
  apply dense_zero (S := {z | z ∈ S ∧ d z ≠ 0}) _ h'.sub hf
  · filter_upwards [he,h'.sub] with z hz hzs hs
    exact (mul_eq_zero.mp (hz (hzs hs))).resolve_right hs.2
  · exact h'.dense.mono fun _ hz hsm => hz hsm.1

theorem weak_denominator (hZ : AnalyticSetAt Z p) :
    ∃ r : LocalRing Z p, r ∈ nonZeroDivisors (LocalRing Z p) ∧
    ∀ u : WeakLocal Z p, ∃ v : LocalRing Z p, u * algebraMap _ (WeakLocal Z p) r =
      algebraMap _ (WeakLocal Z p) v := by
  obtain ⟨d,hd⟩ := common_denominator hZ
  obtain ⟨ha,hn,h⟩ := hd.self_of_nhds
  refine ⟨_,hn,fun u => ?_⟩
  obtain ⟨f,hf,rfl⟩ := weak_surj u
  obtain ⟨g,hg,he⟩ := h _ hf
  refine ⟨_,(weak_scalar_product hf ha hg).mpr ?_⟩
  filter_upwards [he] with z hz hs
  rw [hz hs,mul_comm]

end Oka.Third
