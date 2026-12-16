module

public import ANNS.ChapterII.RankDescentHomChart
public import ANNS.ChapterII.RankDescentReflexive

/-! # ANNS II.3.103. Finite local freeness and the product of ranks for Hom and the sheafified tensor product. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open InternalHom (homSheaf dual dual_finite framed finite_of_framed)

def Frames.hom (b : Frames M r) (d : Frames N s) : Frames (homSheaf M N) (r*s) :=
  ⟨b.I × d.I,b.common d,b.common_cover d,fun p ↦ (b.e p.1).hom (d.e p.2)⟩

theorem hom_rank (h : Rank M r) (k : Rank N s) : Rank (homSheaf M N) (r*s) :=
  ((Frames.ofRank h).hom (Frames.ofRank k)).rank

theorem locally_trivial (h : FiniteLocallyFree M) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ r, Nonempty (Triv M U r) := by
  obtain ⟨U,hx,I,hI,⟨e⟩⟩ := framed h x
  let := Fintype.ofFinite I
  exact ⟨U,hx,_,⟨Triv.reindex e (Fintype.equivFin I)⟩⟩

theorem locally_trivial_iff : FiniteLocallyFree M ↔
    ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ r, Nonempty (Triv M U r) := by
  refine ⟨locally_trivial,fun h ↦ finite_of_framed ?_⟩
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := h x
  exact ⟨U,hx,ULift.{u} (Fin r),inferInstance,⟨e.toChart⟩⟩

theorem finite_of_iso (u : M ≅ N) (h : FiniteLocallyFree N) : FiniteLocallyFree M := by
  apply locally_trivial_iff.mpr
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := locally_trivial h x
  exact ⟨U,hx,r,⟨e.transport u⟩⟩

theorem hom_finite (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) :
    FiniteLocallyFree (homSheaf M N) := by
  apply locally_trivial_iff.mpr
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := locally_trivial h x
  obtain ⟨V,hy,s,⟨f⟩⟩ := locally_trivial k x
  exact ⟨U ⊓ V,⟨hx,hy⟩,r*s,⟨e.hom f⟩⟩

open MonoidalCategory

def tensorHom (M : Modules.Mod X) (k : FiniteLocallyFree N) :
    (Modules.tensor N).obj M ≅ homSheaf (dual N) M :=
  (sheafify X).mapIso ((tensorLeft ((underlying X).obj M)).mapIso
    ((underlying X).mapIso (bidualIso k))) ≪≫
      (InternalHom.tensorIso (framed (dual_finite k))).app M

theorem tensor_rank (h : Rank M r) (k : Rank N s) : Rank ((Modules.tensor N).obj M) (r*s) := by
  rw [Nat.mul_comm]
  exact rank_of_iso (tensorHom M k.finite) (hom_rank (dual_rank k) h)

theorem tensor_finite (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) :
    FiniteLocallyFree ((Modules.tensor N).obj M) :=
  finite_of_iso (tensorHom M k) (hom_finite (dual_finite k) h)

end ANNS.ChapterII.Ringed.RankDescent
