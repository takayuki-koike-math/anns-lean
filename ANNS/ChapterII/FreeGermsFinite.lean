module

public import ANNS.ChapterII.FreeFamilyFinite
public import ANNS.ChapterII.FreeGermsRank

/-! # ANNS II.3.103, Stacks 01C6. Finite local freeness detected by stalks for a locally free sheaf. Zero rings are allowed. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


theorem finite_iff_data :
    FiniteLocallyFree M ↔ ∀ x : X, ∃ D : Opens X, x ∈ D ∧
      ∃ K : Type u, Finite K ∧ Nonempty (FrameGerms.Data M D K) := by
  constructor
  · rintro ⟨q,hq,hf⟩ x
    have ht : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
    obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [ht]; trivial)
    exact ⟨_,hx,_,(hf.isFiniteType i).finite,⟨data (Modules.localBasis q i)⟩⟩
  · intro h
    choose D hd K hk p using h
    refine ⟨generators (M := M) D hd K (fun x ↦ (p x).some),?_,?_⟩
    · constructor
      intro i
      dsimp only [generators]
      rw [GeneratingSections.ofEpi_π]
      infer_instance
    · constructor
      intro i
      constructor
      exact hk i

theorem trivial_of_infinite (p : FrameGerms.Data M U I) (hi : ¬Finite I)
    (hf : Module.Finite (X.presheaf.stalk x) (stalk M x)) (hx : x ∈ U) :
    Subsingleton (stalk M x) := by
  have hs : Subsingleton (X.presheaf.stalk x) := by
    rcases subsingleton_or_nontrivial (X.presheaf.stalk x) with h|h
    · exact h
    · exact (hi (Module.Finite.finite_basis (p.atPoint x hx))).elim
  have zero (z : stalk M x) : z = 0 := calc
    z = (1 : X.presheaf.stalk x) • z := (one_smul _ z).symm
    _ = (0 : X.presheaf.stalk x) • z := by rw [Subsingleton.elim (1 : X.presheaf.stalk x) 0]
    _ = 0 := zero_smul _ z
  exact ⟨fun a b ↦ (zero a).trans (zero b).symm⟩

def emptyData (h : ∀ y : X, y ∈ U → Subsingleton (stalk M y)) :
    FrameGerms.Data M U PEmpty.{u+1} where
  v := PEmpty.elim
  atPoint y hy :=
    letI := h y hy
    Module.Basis.empty _
  agree _ _ i := i.elim

theorem finite_iff_stalk :
    FiniteLocallyFree M ↔ Modules.LocallyFree M ∧
      ∀ x : X, Module.Finite (X.presheaf.stalk x) (stalk M x) := by
  refine ⟨fun h ↦ ⟨h.locallyFree,Family.finite_stalk h.finiteType⟩,fun h ↦ ?_⟩
  apply finite_iff_data.mpr
  intro x
  obtain ⟨D,hd,K,⟨p⟩⟩ := locally_free_iff.mp h.1 x
  by_cases hk : Finite K
  · exact ⟨D,hd,K,hk,⟨p⟩⟩
  · exact ⟨D,hd,PEmpty.{u+1},inferInstance,
      ⟨emptyData (fun y hy ↦ trivial_of_infinite p hk (h.2 y) hy)⟩⟩

theorem finite_iff_finiteType :
    FiniteLocallyFree M ↔ Modules.LocallyFree M ∧ M.IsFiniteType :=
  ⟨fun h ↦ ⟨h.locallyFree,h.finiteType⟩,fun h ↦ finite_iff_stalk.mpr
    ⟨h.1,Family.finite_stalk h.2⟩⟩

end ANNS.ChapterII.Ringed.FreeGerms
