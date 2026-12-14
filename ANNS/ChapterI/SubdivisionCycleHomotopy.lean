module

public import ANNS.ChapterI.DualHomology
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Abel

/-! # Iterating a chain homotopy while retaining small supports

These are the algebraic steps in the small-chain subdivision proof. The
subdivision operators and their support-preserving homotopy are explicit
parameters; the geometric construction of those operators is separate.
No homology comparison conclusion is a premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.Subdivision

variable {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

theorem pow_mem (P : Submodule R B) (s : B →ₗ[R] B)
    (hs : ∀ x ∈ P,s x ∈ P) (N : ℕ) {x : B} (hx : x ∈ P) : (s^N) x ∈ P := by
  induction N with
  | zero => simpa only [pow_zero,one_apply_eq_self] using hx
  | succ N ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact hs _ ih

theorem intertwining_pow (d : A →ₗ[R] B) (s : A →ₗ[R] A) (t : B →ₗ[R] B)
    (h : ∀ x,d (s x)=t (d x)) (N : ℕ) (x : A) : d ((s^N) x)=(t^N) (d x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [pow_succ',mul_apply_eq_comp,h,ih]

/-- Sum of the successive homotopy corrections, retained as a linear map. -/
def iteratedHomotopy (h : B →ₗ[R] A) (s : B →ₗ[R] B) : ℕ → B →ₗ[R] A
  | 0 => 0
  | N+1 => iteratedHomotopy h s N+h.comp (s^N)

theorem iteratedHomotopy_mem (P : Submodule R B) (Q : Submodule R A)
    (h : B →ₗ[R] A) (s : B →ₗ[R] B)
    (hs : ∀ x ∈ P,s x ∈ P) (hh : ∀ x ∈ P,h x ∈ Q)
    (N : ℕ) {x : B} (hx : x ∈ P) : iteratedHomotopy h s N x ∈ Q := by
  induction N with
  | zero => exact Q.zero_mem
  | succ N ih =>
    exact Q.add_mem ih (hh _ (pow_mem P s hs N hx))

theorem iteratedHomotopy_boundary (d : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : B →ₗ[R] A) (s : B →ₗ[R] B)
    (hs : ∀ x,g x=0 → g (s x)=0)
    (hh : ∀ x,g x=0 → d (h x)=x-s x)
    (N : ℕ) {x : B} (hx : g x=0) :
    d (iteratedHomotopy h s N x)=x-(s^N) x := by
  have hpow (k : ℕ) : g ((s^k) x)=0 :=
    pow_mem g.ker s hs k hx
  induction N with
  | zero => simp only [iteratedHomotopy,LinearMap.zero_apply,map_zero,pow_zero,
      one_apply_eq_self,sub_self]
  | succ N ih =>
    change d (iteratedHomotopy h s N x+h ((s^N) x))=x-(s^(N+1)) x
    rw [map_add,ih,hh _ (hpow N),pow_succ',mul_apply_eq_comp]
    abel

/-- Every cycle becomes small up to an actual boundary after enough subdivisions. -/
theorem small_cycle_representative (d : A →ₗ[R] B) (g : B →ₗ[R] C)
    (P : Submodule R B) (h : B →ₗ[R] A) (s : B →ₗ[R] B)
    (hs : ∀ x,g x=0 → g (s x)=0)
    (hh : ∀ x,g x=0 → d (h x)=x-s x)
    (hevent : ∀ x,∃ N,(s^N) x ∈ P) {x : B} (hx : g x=0) :
    ∃ y ∈ P,g y=0 ∧ ∃ b,d b=x-y := by
  obtain ⟨N,hN⟩ := hevent x
  exact ⟨(s^N) x,hN,pow_mem g.ker s hs N hx,
    iteratedHomotopy h s N x,iteratedHomotopy_boundary d g h s hs hh N hx⟩

/-- A small boundary has a small primitive. This is the injectivity step,
and requires the homotopy corrections to retain small supports. -/
theorem small_boundary_primitive (d : A →ₗ[R] B) (g : B →ₗ[R] C)
    (P : Submodule R B) (Q : Submodule R A)
    (h : B →ₗ[R] A) (s : B →ₗ[R] B) (t : A →ₗ[R] A)
    (hs : ∀ x,g x=0 → g (s x)=0)
    (hh : ∀ x,g x=0 → d (h x)=x-s x)
    (hPs : ∀ x ∈ P,s x ∈ P) (hQh : ∀ x ∈ P,h x ∈ Q)
    (hdt : ∀ y,d (t y)=s (d y)) (hevent : ∀ y,∃ N,(t^N) y ∈ Q)
    {x : B} (hx : g x=0) (hPx : x ∈ P) (hboundary : ∃ y,d y=x) :
    ∃ y ∈ Q,d y=x := by
  obtain ⟨y,hy⟩ := hboundary
  obtain ⟨N,hN⟩ := hevent y
  refine ⟨iteratedHomotopy h s N x+(t^N) y,
    Q.add_mem (iteratedHomotopy_mem P Q h s hPs hQh N hPx) hN,?_⟩
  rw [map_add,iteratedHomotopy_boundary d g h s hs hh N hx,
    intertwining_pow d t s hdt,hy,sub_add_cancel]

end ANNS.Subdivision
