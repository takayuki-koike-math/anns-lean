module

public import ANNS.ChapterI.SmoothFunctionMontel
public import ANNS.ChapterI.StrongQuotientDual
public import ANNS.ChapterI.FrechetOpenMapping

/-! # ANNS III.2.132. Finitely many small-diameter pieces for zero neighbourhoods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4400
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Finite partitions into sets of small diameter, at one zero neighbourhood and every scale. -/
def Thin (U : Set E) : Prop :=
  ∃ V ∈ 𝓝 (0 : E), ∀ c : ℂ, ∃ (I : Type) (_ : Finite I) (f : E → I),
    ∀ x ∈ V, ∀ y ∈ V, f x = f y → c • (x-y) ∈ U

/-- A neighbourhood formulation of the Schwartz property. -/
def IsSchwartz (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] : Prop :=
  ∀ U ∈ 𝓝 (0 : E), Thin U

variable {U V : Set E}

theorem thin_univ : Thin (univ : Set E) :=
  ⟨univ,univ_mem,fun _ => ⟨Unit,inferInstance,fun _ => (),fun _ _ _ _ _ => trivial⟩⟩

theorem Thin.mono (s : Thin U) (h : U ⊆ V) : Thin V := by
  obtain ⟨W,w,d⟩ := s
  refine ⟨W,w,fun c => ?_⟩
  obtain ⟨I,i,p,t⟩ := d c
  exact ⟨I,i,p,fun x a y b e => h (t x a y b e)⟩

theorem Thin.inter (s : Thin U) (t : Thin V) : Thin (U ∩ V) := by
  obtain ⟨W,w,d⟩ := s
  obtain ⟨Z,z,b⟩ := t
  refine ⟨W ∩ Z,inter_mem w z,fun c => ?_⟩
  obtain ⟨I,i,p,h⟩ := d c
  obtain ⟨J,j,q,k⟩ := b c
  exact ⟨I × J,inferInstance,fun x => (p x,q x),fun x a y r e =>
    ⟨h x a.1 y r.1 (congrArg Prod.fst e),k x a.2 y r.2 (congrArg Prod.snd e)⟩⟩

theorem Thin.preimage (s : Thin U) (L : F →L[ℂ] E) : Thin (L ⁻¹' U) := by
  obtain ⟨W,w,d⟩ := s
  refine ⟨L ⁻¹' W,L.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using w),
    fun c => ?_⟩
  obtain ⟨I,i,p,t⟩ := d c
  refine ⟨I,i,p ∘ L,fun x a y b e => ?_⟩
  rw [mem_preimage,map_smul,map_sub]
  exact t _ a _ b e

theorem thin_finite {ι : Type} {S : Set ι} (h : S.Finite) (W : ι → Set E)
    (t : ∀ i ∈ S, Thin (W i)) : Thin {x | ∀ i ∈ S, x ∈ W i} := by
  induction S, h using Set.Finite.induction_on with
  | empty => simpa using (thin_univ (E := E))
  | @insert a S _ _ ih =>
    refine ((t a (mem_insert _ _)).inter (ih fun i hi => t _ (mem_insert_of_mem _ hi))).mono ?_
    rintro x ⟨hx,k⟩ i hi
    rcases mem_insert_iff.mp hi with rfl|hi
    · exact hx
    exact k i hi

end ANNS.ChapterIII.SupportDuality
