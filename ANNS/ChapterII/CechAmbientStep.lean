module

public import ANNS.ChapterII.CechAmbientZero

/-! # ANNS II.3.118. Representatives in ambient sheaf cohomology and refinement. -/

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

namespace Along

variable {F : AbSheaf X} {Z : Set X}

open Trace
variable {U : ι → Opens X} {V : κ → Opens X} {G : AbSheaf X} {n : ℕ}
attribute [local instance] left right additive

theorem cm_trace (Z : Set X) (f : F ⟶ G) (a : A F U n) :
    cm (tr Z ∘ U) (Trace.map Z f) n (onC Z F U n a) = onC Z G U n (cm U f n a) := by
  funext t
  exact (onSec_natural Z f (meet U t) (a t)).symm

variable {T : ShortComplex (AbSheaf X)}

theorem represents_step (h : T.ShortExact) (a : A T.X₁ U (n+1))
    (ha : d T.X₁ U (n+1) a = 0) (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a)
    (y : ambient T.X₃ (iSup U) n)
    (hy : Represents (cl (cm U T.g n b) (shift_closed b a hb)) y) :
    Represents (cl a ha) (y.comp h.extClass rfl) := by
  intro Z hu
  rw [theta_delta hu h,hy Z hu,result,result,cl_onC,cl_onC]
  have hh := h.map_of_exact (inverse Z)
  refine (boundary_lift hh ((tr_cover_iff Z U).mpr hu) _ _ (onC Z T.X₂ U n b)
    (cm_trace Z T.g b) _ _ ?_).symm
  change cm _ (Trace.map Z T.f) _ _ = d (Trace.inv Z T.X₂) (tr Z ∘ U) n _
  rw [cm_trace,d_onC,hb]

/-- A single class on the union realizes all of the trace comparisons.
No acyclicity and no topological restriction on the trace are required. -/
theorem represents_exists (z : Hc F U n) : ∃ x, Represents z x := by
  induction n generalizing F with
  | zero => exact represents_zero z
  | succ n ih =>
    obtain ⟨a,ha,rfl⟩ := cl_surj z
    have hc : d (row F).X₂ U (n+1) (cm U (row F).f (n+1) a) = 0 := by
      rw [d_cm,ha,map_zero]
    obtain ⟨b,hb⟩ := Along.injective_exact (row F).X₂ _ hc
    have hb' : d (row F).X₂ U n b = cm U (row F).f (n+1) a := hb
    obtain ⟨y,hy⟩ := ih (cl (cm U (row F).g n b) (shift_closed b a hb'))
    exact ⟨_,represents_step (seq F) a ha b hb' y hy⟩

theorem represents_refine (r : Refinement U V) (z : Hc F U n)
    (x : ambient F (iSup U) n) (hx : Represents z x) :
    Represents (onH F.obj r n z)
      (restriction (iSup_le fun j ↦ (r.le j).trans (le_iSup U (r.index j))) x) := by
  intro Z h
  have hu : Z ⊆ (iSup U : Opens X) := by
    intro z hz
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (h hz)
    exact Opens.mem_iSup.mpr ⟨r.index j,r.le j hj⟩
  rw [theta_res h hu,hx Z hu,result,result,onCoh_pull]
  exact (kappa_refine (F := Trace.inv Z F) (Trace.refine Z r) ((tr_cover_iff Z U).mpr hu)
    ((tr_cover_iff Z V).mpr h) _).symm

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
