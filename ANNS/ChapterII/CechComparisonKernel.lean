module

public import ANNS.ChapterII.CechCanonicalComparison

/-! # ANNS II.3.79. A kernel criterion for the Leray and paracompact comparisons -/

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

theorem cl_zero_degree (hu : iSup U = ⊤) (a : A F U 0) (ha : d F U 0 a = 0)
    (hz : cl a ha = 0) : a = 0 := by
  obtain ⟨s,h⟩ := (gluing F U hu a ha).exists
  have e : (example_3_75 F U hu).hom s = 0 :=
    (aug_rep hu s).trans ((cl_eq_mk _ a _ ha h).trans hz)
  have hs := (ModuleCat.mono_iff_injective (example_3_75 F U hu).hom).mp inferInstance
    (e.trans (map_zero _).symm)
  exact h.symm.trans ((congrArg (augmentation F U) hs).trans (map_zero _))

theorem onto_injective [Injective F] (hu : iSup U = ⊤) (n : ℕ) :
    Function.Surjective (kappa F n hu) := by
  cases n with
  | zero => exact (bijective_zero F hu).2
  | succ n => exact fun _ ↦ ⟨0,Subsingleton.elim _ _⟩

theorem shift_kernel (h : T.ShortExact) [Injective T.X₂] (hu : iSup U = ⊤)
    (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (hz : kappa T.X₁ (n+1) hu (cl a ha) = 0) :
    ∃ (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a),
      kappa T.X₃ n hu (cl (cm U T.g n b) (shift_closed b a hb)) = 0 := by
  obtain ⟨b,hb⟩ := shift_down T hu a ha
  rw [kappa_primitive h hu a ha b hb] at hz
  obtain ⟨y,hy⟩ := connectingS_kernel h _ hz
  obtain ⟨w,rfl⟩ := onto_injective (F := T.X₂) hu n y
  obtain ⟨c,hc,rfl⟩ := cl_surj w
  have he : d T.X₂ U n (b-c) = cm U T.f (n+1) a := by rw [map_sub,hb,hc,sub_zero]
  refine ⟨b-c,he,?_⟩
  have e : cl (cm U T.g n (b-c)) (shift_closed (b-c) a he) =
      cl (cm U T.g n b) (shift_closed b a hb) - hm U T.g n (cl c hc) := by
    rw [cl_cm,← cl_sub]
    exact cl_eq_mk _ _ _ _ (map_sub _ _ _)
  rw [e,map_sub,kappa_natural,hy,sub_self]

theorem cancel_primitive (h : T.ShortExact) (a : A T.X₁ U (n+1))
    (ha : d T.X₁ U (n+1) a = 0) (b : A T.X₂ U n)
    (hb : d T.X₂ U n b = cm U T.f (n+1) a) (he : cm U T.g n b = 0) : cl a ha = 0 := by
  obtain ⟨t,ht⟩ := cm_kernel h _ he
  refine (cl_zero_iff a ha).mpr ⟨t,?_⟩
  have := h.mono_f
  apply cm_mono U T.f _
  rw [← d_cm,ht,hb]

theorem cancel_lift (h : T.ShortExact) (a : A T.X₁ U (n+2))
    (ha : d T.X₁ U (n+2) a = 0) (b : A T.X₂ U (n+1))
    (hb : d T.X₂ U (n+1) b = cm U T.f (n+2) a)
    (c : A T.X₂ U n) (he : d T.X₃ U n (cm U T.g n c) = cm U T.g (n+1) b) :
    cl a ha = 0 := by
  refine cancel_primitive h a ha (b - d T.X₂ U n c) ?_ ?_
  · rw [map_sub,hb]
    exact sub_eq_self.mpr (coboundary_sq _ _ _ _)
  · rw [map_sub,← d_cm,he,sub_self]

end Comparison

end OrderedCech

end ANNS.ChapterII
