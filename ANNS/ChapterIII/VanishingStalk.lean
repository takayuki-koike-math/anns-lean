module

public import ANNS.ChapterIII.CoherentDefinition

/-! # ANNS III.1.37–38. Local finite generation near a vanishing stalk -/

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

open Oka.Transfer (rst rst_zero)

def FiniteAt (M : SheafOfModules.{0} R) (p : X) : Prop :=
  ∃ U : Opens X, p ∈ U ∧ ∃ (r : ℕ) (s : Fin r → Sec M U), Spans M s

theorem LocallyFinitelyGenerated.atPoint (h : LocallyFinitelyGenerated M) (p : X) :
    FiniteAt M p := h p

theorem simultaneous_zero [Finite I] (h : x ∈ U) (s : I → Sec M U)
    (e : ∀ i, germ M h (s i) = 0) :
    ∃ (W : Opens X) (j : W ≤ U), x ∈ W ∧ ∀ i, rst M j (s i) = 0 := by
  have he (i : I) : germ M h (s i) = germ M h 0 := (e i).trans (map_zero _).symm
  choose D hd j _ hj using fun i ↦ agree_near h h _ _ (he i)
  let W : Opens X := ⟨(U : Set X) ∩ ⋂ i, (D i : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (D i).isOpen)⟩
  have l (i : I) : W ≤ D i := fun _ hw ↦ Set.mem_iInter.mp hw.2 i
  refine ⟨W,fun _ hw ↦ hw.1,⟨h,Set.mem_iInter.mpr hd⟩,fun i ↦ ?_⟩
  simpa only [Oka.Transfer.rst_rst,rst_zero] using congrArg (rst M (l i)) (hj i)

theorem FiniteAt.zero_near (h : FiniteAt M x) (hz : Subsingleton (fiber M x)) :
    ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, Subsingleton (fiber M y) := by
  obtain ⟨U,hx,r,s,hs⟩ := h
  obtain ⟨W,j,hw,e⟩ := simultaneous_zero hx s (fun i ↦ hz.elim _ _)
  refine ⟨W,hw,fun y hy ↦ ?_⟩
  have g (i : Fin r) : germ M (j hy) (s i) = 0 := by
    rw [← germ_res j hy,e i,map_zero]
  have zero (z : fiber M y) : z = 0 := by
    obtain ⟨b,hb⟩ := (spans_iff s).mp hs y (j hy) z
    rw [← hb]
    simp [g]
  exact ⟨fun a b ↦ (zero a).trans (zero b).symm⟩

theorem finiteAt_zero_iff (hz : Subsingleton (fiber M x)) :
    FiniteAt M x ↔ ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, Subsingleton (fiber M y) := by
  refine ⟨fun h ↦ h.zero_near hz,?_⟩
  rintro ⟨W,hw,e⟩
  exact ⟨W,hw,0,Fin.elim0,(empty_spans M W).mpr e⟩

theorem LocallyFinitelyGenerated.isClosed_support (h : LocallyFinitelyGenerated M) :
    IsClosed {x | ¬ Subsingleton (fiber M x)} := by
  rw [← isOpen_compl_iff]
  simp only [Set.compl_ofPred,not_not]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W,hw,e⟩ := (h.atPoint x).zero_near hx
  exact ⟨W,fun y hy ↦ e y hy,W.isOpen,hw⟩

end ANNS.ChapterIII.Coherence
