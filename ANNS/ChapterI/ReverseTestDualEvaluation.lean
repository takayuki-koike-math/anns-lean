module

public import ANNS.ChapterI.ReverseTestDual

/-! # Evaluation identifies reversed algebraic cohomology with the dual of test cohomology

The algebraic extension argument works in arbitrary dimension. Both endpoint
degrees use the original nonnegative quotients, including the zero boundary in
degree zero. Only the incoming boundary at geometric degree zero uses the
dimension bound on the test spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ANNS.ReverseTestDual
open NonnegativeCohomology Function

variable (n : ℕ) {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module ℂ (C j)]
    (δ : ∀ q, C q →ₗ[ℂ] C (q+1)) (hδ : ∀ q x, δ (q+1) (δ q x)=0)
    (p q : ℕ) (h : p+q=n)

def evaluateCycle (T : cycles (d n δ) p) : Module.Dual ℂ (Cohomology δ hδ q) :=
  (boundaries δ hδ q).liftQ
    ((atDegree n C p q h T.val).comp (cycles δ q).subtype) (by
      cases q with
      | zero => exact bot_le
      | succ q =>
        rintro _ ⟨x,rfl⟩
        exact (cycle_iff_succ n δ p q h T.val).mp T.property x)

def evaluateCycles : cycles (d n δ) p →ₗ[ℂ] Module.Dual ℂ (Cohomology δ hδ q) where
  toFun := evaluateCycle n δ hδ p q h
  map_add' S T := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (boundaries δ hδ q).mkQ_surjective x
    change atDegree n C p q h (S.val+T.val) x.val=_
    rw [map_add]
    rfl
  map_smul' z T := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (boundaries δ hδ q).mkQ_surjective x
    change atDegree n C p q h (z • T.val) x.val=_
    rw [map_smul]
    rfl

theorem evaluateCycles_apply (T : cycles (d n δ) p) (x : cycles δ q) :
    evaluateCycles n δ hδ p q h T (classOf δ hδ q x)=atDegree n C p q h T.val x.val := rfl

theorem boundaries_le_ker :
    boundaries (d n δ) (d_square n δ hδ) p ≤ (evaluateCycles n δ hδ p q h).ker := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨S,rfl⟩
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (boundaries δ hδ q).mkQ_surjective x
    change atDegree n C (p+1) q h (d n δ p S) x.val=0
    rw [d_atDegree n δ p q (by omega), LinearMap.smul_apply, LinearMap.comp_apply,
      show δ q x.val=0 from x.property, map_zero, smul_zero]

def evaluation : Cohomology (d n δ) (d_square n δ hδ) p →ₗ[ℂ] Module.Dual ℂ (Cohomology δ hδ q) :=
  (boundaries (d n δ) (d_square n δ hδ) p).liftQ (evaluateCycles n δ hδ p q h)
    (boundaries_le_ker n δ hδ p q h)

theorem evaluation_classOf (T : cycles (d n δ) p) (x : cycles δ q) :
    evaluation n δ hδ p q h (classOf _ (d_square n δ hδ) p T)
      (classOf δ hδ q x)=atDegree n C p q h T.val x.val := rfl

theorem evaluation_surjective : Surjective (evaluation n δ hδ p q h) := by
  intro φ
  let v : cycles δ q →ₗ[ℂ] ℂ := φ.comp (classOf δ hδ q)
  obtain ⟨w,hw⟩ := v.exists_extend
  let T := (atDegree n C p q h).symm w
  have he (x : cycles δ q) : atDegree n C p q h T x.val=φ (classOf δ hδ q x) := by
    rw [show atDegree n C p q h T=w from LinearEquiv.apply_symm_apply _ _]
    exact LinearMap.congr_fun hw x
  have hT : d n δ p T=0 := by
    cases q with
    | zero => rw [d_eq_zero n δ p (by omega), LinearMap.zero_apply]
    | succ q =>
      apply (cycle_iff_succ n δ p q h T).mpr
      intro x
      have hx : classOf δ hδ (q+1) (boundary δ hδ q x)=0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
      exact (he (boundary δ hδ q x)).trans (by rw [hx,map_zero])
  refine ⟨classOf _ (d_square n δ hδ) p ⟨T,hT⟩,?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (boundaries δ hδ q).mkQ_surjective x
  exact he x

theorem evaluation_injective (htop : Subsingleton (C (n+1))) :
    Injective (evaluation n δ hδ p q h) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro T hT
  let u := atDegree n C p q h T.val
  have hu : (δ q).ker ≤ u.ker := by
    intro x hx
    exact LinearMap.congr_fun (show evaluateCycles n δ hδ p q h T=0 from hT)
      (classOf δ hδ q ⟨x,hx⟩)
  cases p with
  | zero =>
    change T=0
    apply Subtype.ext
    apply (atDegree n C 0 q h).injective
    rw [Submodule.coe_zero, map_zero]
    apply LinearMap.ext
    intro x
    have hq : q=n := by omega
    have : Subsingleton (C (q+1)) := hq.symm ▸ htop
    exact hu (show x ∈ (δ q).ker from Subsingleton.elim _ _)
  | succ p =>
    let v := DualHomology.factorOnRange (δ q) u hu
    obtain ⟨w,hw⟩ := v.exists_extend
    have hw' : w.comp (δ q)=u := by
      apply LinearMap.ext
      intro x
      exact (LinearMap.congr_fun hw ((δ q).rangeRestrict x)).trans
        (DualHomology.factorOnRange_apply (δ q) u hu x)
    refine ⟨(atDegree n C p (q+1) (by omega)).symm ((CurrentSigns.sign n q)⁻¹ • w),?_⟩
    apply Subtype.ext
    apply (atDegree n C (p+1) q h).injective
    change atDegree n C (p+1) q h (d n δ p _)=u
    rw [d_atDegree n δ p q (by omega),LinearEquiv.apply_symm_apply,LinearMap.smul_comp,
      hw',smul_inv_smul₀ (CurrentSigns.sign_ne_zero n q)]

def evaluationEquiv (htop : Subsingleton (C (n+1))) :
    Cohomology (d n δ) (d_square n δ hδ) p ≃ₗ[ℂ] Module.Dual ℂ (Cohomology δ hδ q) :=
  LinearEquiv.ofBijective (evaluation n δ hδ p q h)
    ⟨evaluation_injective n δ hδ p q h htop, evaluation_surjective n δ hδ p q h⟩

end ANNS.ReverseTestDual
