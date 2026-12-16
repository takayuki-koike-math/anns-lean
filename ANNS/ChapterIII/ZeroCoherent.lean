module

public import ANNS.ChapterIII.ThreeLemma
public import ANNS.ChapterIII.UniformRelations

/-! # ANNS III.1.39. Empty sums and binary coproducts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open ZeroObject
open Oka.Transfer (Equation rst rst_zero)

theorem zero_section (h : IsZero M) (t : Sec M V) : t = 0 :=
  congrArg (fun f : M ⟶ M ↦ f.val.app (op V) t) (h.eq_of_src (𝟙 M) 0)

theorem zero_fiber (h : IsZero M) (x : X) : Subsingleton (fiber M x) := by
  have all (z : fiber M x) : z = 0 := by
    obtain ⟨V,_,hv,t,rfl⟩ := smaller (show x ∈ (⊤ : Opens X) from trivial) z
    rw [zero_section h t,map_zero]
  exact ⟨fun a b ↦ (all a).trans (all b).symm⟩

/-- Empty coproducts are coherent even without an assumption on the ring sheaf.
The kernel for an arbitrary tuple of zero sections has the standard generators. -/
theorem coherent_of_zero (h : IsZero M) : Coherent M := by
  refine ⟨fun x ↦ ⟨⊤,trivial,0,Fin.elim0,(empty_spans M ⊤).mpr
    (fun y _ ↦ zero_fiber h y)⟩,fun V q s ↦ (relations_iff_uniform _).mpr ?_⟩
  intro p hp
  let G : Fin q → Fin q → Coeff R V := fun i j ↦ if i = j then 1 else 0
  refine ⟨V,le_rfl,hp,Fin q,inferInstance,G,fun _ ↦ zero_section h _,fun x hx a _ ↦
    ⟨a,fun u ↦ ?_⟩⟩
  rw [Finset.sum_eq_single u]
  · simp [G]
  · intro i _ hi; simp [G,hi]
  · simp

theorem coherent_zero (R : RingSheaf X) : Coherent (0 : SheafOfModules.{0} R) :=
  coherent_of_zero (isZero_zero _)

theorem Coherent.coprod {N : SheafOfModules.{0} R} (a : Coherent M) (b : Coherent N) :
    Coherent (M ⨿ N) :=
  (a.biprod b).of_iso (biprod.isoCoprod M N)

end ANNS.ChapterIII.Coherence
