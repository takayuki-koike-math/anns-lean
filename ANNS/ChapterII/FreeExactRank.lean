module

public import ANNS.ChapterII.FreeExactExtension

/-! # ANNS II.3.103, II.3.108. Additivity for a specified finite rank, even on zero-ring loci. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}
variable {r s : ℕ}

theorem rank_iff_data :
    Rank M r ↔ ∀ x : X, ∃ D : Opens X, x ∈ D ∧ ∃ K : Type u,
      Nonempty (K ≃ Fin r) ∧ Nonempty (FrameGerms.Data M D K) := by
  constructor
  · rintro ⟨q,hq,hf⟩ x
    have ht : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
    obtain ⟨i,hx⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [ht]; trivial)
    exact ⟨_,hx,_,hf i,⟨data (Modules.localBasis q i)⟩⟩
  · intro h
    choose D hd K hk p using h
    refine ⟨generators (M := M) D hd K (fun x ↦ (p x).some),?_,fun i ↦ hk i⟩
    constructor
    intro i
    dsimp only [generators]
    rw [GeneratingSections.ofEpi_π]
    infer_instance

theorem rank_add (h : C.ShortExact) (h₁ : Rank C.X₁ r) (h₃ : Rank C.X₃ s) :
    Rank C.X₂ (r + s) := by
  apply rank_iff_data.mpr
  intro x
  obtain ⟨U,hu,I,⟨e⟩,⟨p⟩⟩ := rank_iff_data.mp h₁ x
  obtain ⟨V,hv,K,⟨d⟩,⟨q⟩⟩ := rank_iff_data.mp h₃ x
  have : Finite K := Finite.of_equiv (Fin s) d.symm
  obtain ⟨D,hd,b⟩ := middle_basis h p q hu hv
  exact ⟨D,hd,I ⊕ K,⟨(Equiv.sumCongr e d).trans finSumFinEquiv⟩,b⟩

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
