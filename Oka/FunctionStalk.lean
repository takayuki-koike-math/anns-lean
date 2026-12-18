module

public import Oka.StalkModel
public import Oka.OnSubset

/-! Compute stalks of sheaves of functions with representatives only on part of the domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.StalkModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open AnalyticSheaf

variable (D : Set V) (S : Set V) (p : D)
variable (F : TopCat.Presheaf RingCat.{0} (TopCat.of D))
variable {A : Type} [Ring A]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem functions (hS : ∀ᶠ z in 𝓝 p.val, z ∈ S → z ∈ D)
    (r : A →+* Germ (𝓝[S] p.val) ℂ) (hr : Function.Injective r)
    (v : ∀ (U : Opens D) (x : U), x.val.val ∈ S → F.obj (op U) →+* ℂ)
    (res : ∀ {U W : Opens D} (i : U ⟶ W) (x : U) (hx : x.val.val ∈ S) s,
      v U x hx (F.map i.op s) = v W ⟨x.val,i.le x.property⟩ hx s)
    (ext : ∀ (U : Opens D) (s t : F.obj (op U)),
      (∀ (x : U) (hx : x.val.val ∈ S), v U x hx s = v U x hx t) → s = t)
    (rep : ∀ (U : Opens D) (_hp : p ∈ U) (s : F.obj (op U)),
      ∃ (a : A) (f : V → ℂ), r a = f ∧
        ∀ᶠ z in 𝓝 p.val, ∀ (x : U) (hx : x.val.val ∈ S), x.val.val = z → f z = v U x hx s)
    (lift : ∀ a : A, ∃ (U : Opens D) (_ : p ∈ U) (s : F.obj (op U)) (f : V → ℂ),
      r a = f ∧ ∀ (x : U) (hx : x.val.val ∈ S), f x.val.val = v U x hx s) :
    Nonempty (F.stalk p ≃+* A) := by
  choose φ f hf he using rep
  have hpU (U : Opens D) (h : p ∈ U) : ∀ᶠ z in 𝓝 p.val, z ∈ S → ∃ x : U, x.val.val = z := by
    filter_upwards [Intrinsic.relative_near h,hS] with z hz hs hm
    exact ⟨⟨⟨z,hs hm⟩,hz (hs hm)⟩,rfl⟩
  suffices ∃ e : F.stalk p ≃+* A, ∀ (U : Opens D) (h : p ∈ U) (s : F.obj (op U)),
      e (F.germ U p h s) = φ U h s from ⟨this.choose⟩
  apply equiv F p φ
  · intro U W i h s
    apply hr
    rw [hf,hf]
    apply Germ.coe_eq.mpr
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hpU U h,he U h (F.map i.op s),he W (i.le h) s] with z hz ha hb hs
    obtain ⟨x,rfl⟩ := hz hs
    exact (ha x hs rfl).trans ((res i x hs s).trans (hb _ hs rfl).symm)
  · intro U h s t hst
    have eq := congrArg r hst
    rw [hf,hf] at eq
    have hnear := eventually_nhdsWithin_iff.mp (Germ.coe_eq.mp eq)
    obtain ⟨L,hsub,ho,hp⟩ := mem_nhds_iff.mp (hnear.and ((he U h s).and (he U h t)))
    let W : Opens D := U ⊓ ⟨Subtype.val ⁻¹' L,ho.preimage continuous_subtypeVal⟩
    let i : W ⟶ U := homOfLE inf_le_left
    refine ⟨W,⟨h,hp⟩,i,ext W _ _ ?_⟩
    intro x hx
    obtain ⟨hh,hs,ht⟩ := hsub (show x.val.val ∈ L from x.property.2)
    rw [res,res,← hs _ hx rfl,← ht _ hx rfl]
    exact hh hx
  · intro b
    obtain ⟨U,h,s,g,hg,hge⟩ := lift b
    refine ⟨U,h,s,hr ?_⟩
    rw [hf,hg]
    apply Germ.coe_eq.mpr
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hpU U h,he U h s] with z hz hs hx
    obtain ⟨x,rfl⟩ := hz hx
    exact (hs x hx rfl).trans (hge x hx).symm
  · intro U h s t
    apply hr
    rw [map_add,hf,hf,hf,← Germ.coe_add]
    apply Germ.coe_eq.mpr
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hpU U h,he U h (s+t),he U h s,he U h t] with z hz hst hs ht hx
    obtain ⟨x,rfl⟩ := hz hx
    rw [Pi.add_apply,hst x hx rfl,hs x hx rfl,ht x hx rfl,map_add]
  · intro U h s t
    apply hr
    rw [map_mul,hf,hf,hf,← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hpU U h,he U h (s*t),he U h s,he U h t] with z hz hst hs ht hx
    obtain ⟨x,rfl⟩ := hz hx
    rw [Pi.mul_apply,hst x hx rfl,hs x hx rfl,ht x hx rfl,map_mul]

end Oka.StalkModel
