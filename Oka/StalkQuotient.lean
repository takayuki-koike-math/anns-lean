module

public import Oka.ModuleStalk

/-! Universal property of simultaneous reduction on stalks. This also applies before proving coherence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {p : Y}
variable {P Q T : SheafOfModules.{0} B.R}


theorem morph_comp (a : P ⟶ Q) (b : Q ⟶ T) (x : G P p) :
    morph p (a ≫ b) x = morph p b (morph p a x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,morph_germ,morph_germ]
  rfl

theorem germ_coker (a : P ⟶ Q) (x : G Q p) (h : morph p (cokernel.π a) x = 0) :
    ∃ y, morph p a y = x := by
  let u := kernel.lift (cokernel.π a) a (cokernel.condition a)
  have he : Epi u :=
    (ShortComplex.exact_iff_epi_kernel_lift _).mp (ShortComplex.exact_cokernel a)
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ] at h
  obtain ⟨V,hv,i,e⟩ := vanishes h
  rw [← action_res] at e
  obtain ⟨w,hw⟩ := exists_kernelSection _ V _ e
  obtain ⟨y,hy⟩ := onto p u (germ _ hv w)
  refine ⟨y,?_⟩
  have ht : u ≫ kernel.ι (cokernel.π a) = a := kernel.lift_ι _ _ _
  exact (congrArg (fun f => morph p f y) ht.symm).trans (by
    rw [morph_comp,hy,morph_germ,hw,at_res])

theorem mod_zero {D : Type} [AddCommGroup D] [Module (K B) D]
    (l : List B.Global) (v : G P p →ₗ[K B] D)
    (h : ∀ z ∈ l, ∀ t, v (morph p (Cuts.multiply P z) t) = 0)
    (x : G P p) (hx : morph p (Cuts.toMod P l) x = 0) : v x = 0 := by
  induction l generalizing x with
  | nil =>
    obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [morph_germ] at hx
    exact (congrArg v (show germ P hu s = 0 from hx)).trans (map_zero v)
  | cons z l ih =>
    rw [Cuts.toMod,morph_comp] at hx
    obtain ⟨y,hy⟩ := germ_coker _ _ hx
    obtain ⟨w,rfl⟩ := onto p (Cuts.toMod P l) y
    have he : morph p (Cuts.toMod P l) (x - morph p (Cuts.multiply P z) w) = 0 := by
      rw [map_sub,← morph_comp,Cuts.natural,morph_comp]
      exact sub_eq_zero.mpr hy.symm
    have hv := ih (fun t ht => h t (List.mem_cons_of_mem z ht)) _ he
    rwa [map_sub,h _ List.mem_cons_self,sub_zero] at hv

theorem by_ker {R D E F : Type} [Ring R] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup F] [Module R D] [Module R E] [Module R F] (u : D →ₗ[R] E) (v : D →ₗ[R] F)
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (h : ∀ x, u x = 0 ↔ v x = 0) :
    ∃ e : E ≃ₗ[R] F, ∀ x, e (u x) = v x := by
  have he : u.ker = v.ker := by ext x; exact h x
  let d := Submodule.quotEquivOfEq _ _ he
  refine ⟨(u.quotKerEquivOfSurjective hu).symm.trans (d.trans (v.quotKerEquivOfSurjective hv)),?_⟩
  intro x
  rw [LinearEquiv.trans_apply,show u x = u.quotKerEquivOfSurjective hu (u.ker.mkQ x) from rfl,
    LinearEquiv.symm_apply_apply]
  rfl


theorem factor_surj {R D E F : Type} [Ring R] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup F] [Module R D] [Module R E] [Module R F] (u : D →ₗ[R] E) (v : D →ₗ[R] F)
    (hu : Function.Surjective u) (h : ∀ x, u x = 0 → v x = 0) :
    ∃ w : E →ₗ[R] F, ∀ x, w (u x) = v x := by
  refine ⟨(u.ker.liftQ v (fun x hx => h x hx)).comp
    (u.quotKerEquivOfSurjective hu).symm.toLinearMap,?_⟩
  intro x
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,
    show u x = u.quotKerEquivOfSurjective hu (u.ker.mkQ x) from rfl,
    LinearEquiv.symm_apply_apply]
  rfl

end Oka.Grauert.AtPoint
