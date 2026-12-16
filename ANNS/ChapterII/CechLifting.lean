module

public import ANNS.ChapterII.CechCalculus

/-! # ANNS II.3.79. Lifting along an exact triple and shifting a cocycle -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

variable {T : ShortComplex (AbSheaf X)}

theorem cm_zero (F G : AbSheaf X) (a : A F U n) : cm U (0 : F ⟶ G) n a = 0 := rfl

theorem cm_complex (T : ShortComplex (AbSheaf X)) (a : A T.X₁ U n) :
    cm U T.g n (cm U T.f n a) = 0 := by rw [cm_comp,T.zero,cm_zero]

theorem cm_mono (U : ι → Opens X) (f : F ⟶ G) [Mono f] (n : ℕ) :
    Function.Injective (cm U f n) := by
  intro a b he
  funext t
  let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ _).obj (op (meet U t))
  exact (AddCommGrpCat.mono_iff_injective (E.map f)).mp inferInstance (congrFun he t)

theorem cm_kernel (h : T.ShortExact) (b : A T.X₂ U n) (hb : cm U T.g n b = 0) :
    ∃ a : A T.X₁ U n, cm U T.f n a = b := by
  have he (t : Fin (n+1) → ι) : ∃ x, T.f.hom.app (op (meet U t)) x = b t := by
    let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (CategoryTheory.evaluation _ _).obj (op (meet U t))
    have hx := (CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
      E).mp inferInstance T h
    exact (ShortComplex.ab_exact_iff _).mp hx.1 (b t) (congrFun hb t)
  choose a ha using he
  exact ⟨a,funext ha⟩

theorem shift_down (T : ShortComplex (AbSheaf X)) [Injective T.X₂] (hu : iSup U = ⊤)
    (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0) :
    ∃ b : A T.X₂ U n, d T.X₂ U n b = cm U T.f (n+1) a := by
  exact injective_exact T.X₂ hu _ (show d T.X₂ U (n+1) _ = 0 by rw [d_cm,ha,map_zero])

theorem shift_closed (b : A T.X₂ U n) (a : A T.X₁ U (n+1))
    (hb : d T.X₂ U n b = cm U T.f (n+1) a) : d T.X₃ U n (cm U T.g n b) = 0 := by
  rw [d_cm,hb,cm_complex]

theorem shift_up (h : T.ShortExact) (b : A T.X₂ U n)
    (hb : d T.X₃ U n (cm U T.g n b) = 0) :
    ∃ a : A T.X₁ U (n+1), d T.X₁ U (n+1) a = 0 ∧ d T.X₂ U n b = cm U T.f (n+1) a := by
  rw [d_cm] at hb
  obtain ⟨a,ha⟩ := cm_kernel h _ hb
  refine ⟨a,?_,ha.symm⟩
  have := h.mono_f
  apply cm_mono U T.f _
  rw [← d_cm,ha,map_zero]
  exact coboundary_sq _ _ _ _

theorem cl_eq_mk (a b : A F U n) (ha : d F U n a = 0) (hb : d F U n b = 0)
    (e : a = b) : cl a ha = cl b hb := by subst b; rfl

theorem cl_add (a b : A F U n) (ha : d F U n a = 0) (hb : d F U n b = 0) :
    cl (a+b) (by rw [map_add,ha,hb,add_zero]) = cl a ha + cl b hb := by
  apply sub_eq_iff_eq_add.mp
  refine (cl_sub (a+b) b _ hb).symm.trans (cl_eq_mk _ _ _ _ (add_sub_cancel_right _ _))

theorem cl_change {a b : A F U (n+1)} (ha : d F U (n+1) a = 0)
    (hb : d F U (n+1) b = 0) :
    cl a ha = cl b hb ↔ ∃ t, d F U n t = a-b := by
  rw [← sub_eq_zero,← cl_sub,cl_zero_iff]

end Comparison

end OrderedCech

end ANNS.ChapterII
