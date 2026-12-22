module

public import Oka.ShortLinear

/-! A linear exact sequence from the quotient by one endomorphism to the kernel of the next, with the given comparison map. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 89000
variable {A B D E G L : Type}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]
variable [AddCommGroup G] [AddCommGroup L]
variable [Module ℂ A] [Module ℂ B] [Module ℂ D] [Module ℂ E]
variable [Module ℂ G] [Module ℂ L]
variable {a : A →ₗ[ℂ] A} {b : A →ₗ[ℂ] B} {d : B →ₗ[ℂ] D} {e : D →ₗ[ℂ] D}
variable {q : A →ₗ[ℂ] E} {u : E →ₗ[ℂ] L} (i : B ≃ₗ[ℂ] L)
variable (h : Function.Exact a b) (j : Function.Exact b d) (k : Function.Exact d e)

def windowBoundary {d : B →ₗ[ℂ] D} {e : D →ₗ[ℂ] D} (k : Function.Exact d e) :
    L →ₗ[ℂ] e.ker :=
  LinearMap.codRestrict _ (d.comp i.symm.toLinearMap) (fun _ => (k _).mpr ⟨_,rfl⟩)

include h j in
theorem linear_window (v : Function.Surjective q) (t : q.ker = a.range)
    (w : ∀ x, i (b x) = u (q x)) :
    ShortLinear u (windowBoundary i k) := by
  refine ⟨?_,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y l
    obtain ⟨x,rfl⟩ := v y
    rw [← LinearMap.mem_ker,t,← show b x = 0 ↔ x ∈ a.range from h x]
    exact i.injective ((w x).trans (l.trans (map_zero i).symm))
  · intro z
    have p : windowBoundary i k z = 0 ↔ d (i.symm z) = 0 :=
      ⟨fun l => congrArg Subtype.val l,fun l => Subtype.ext l⟩
    rw [p,j]
    constructor
    · rintro ⟨x,l⟩
      exact ⟨q x,(w x).symm.trans ((congrArg i l).trans (i.apply_symm_apply z))⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := v y
    exact ⟨x,i.eq_symm_apply.mpr (w x)⟩
  · intro x
    obtain ⟨y,l⟩ := (k x.val).mp x.property
    exact ⟨i y,Subtype.ext ((congrArg d (i.symm_apply_apply y)).trans l)⟩
end Oka.Grauert.Hyper
