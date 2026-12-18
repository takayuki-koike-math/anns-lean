module

public import ANNS.ChapterIII.ModelNullstellensatz
public import ANNS.ChapterIII.SpaceVanishingIdeal

/-! # ANNS III.2.37. The simultaneous ambient zero set is the image of the quotient zero set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open IteratedQuotient LocalCoordinates

def ZeroSet (s : Fin m → Sections R.space U) : Set R.space :=
  {y | ∃ h : y ∈ U, ∀ i, R.value (U := U) ⟨y,h⟩ (s i) = 0}

theorem zeros_iff (s : Fin m → Sections R.space U) (hy : x ∈ U) :
    x ∈ ZeroSet (R := R) s ↔ ∀ i, R.value (U := U) ⟨x,hy⟩ (s i) = 0 :=
  ⟨fun h ↦ h.choose_spec,fun h ↦ ⟨hy,h⟩⟩

theorem in_zeros (s : Fin m → Sections R.space ⊤) (x : R.space) :
    x ∈ ZeroSet (R := R) s ↔ ∀ i, atPointValue R x (s i) = 0 :=
  zeros_iff (R := R) s trivial

variable (g : Fin n → Sections R.space ⊤) (f : Fin m → Sections R.space ⊤)
    (s : Fin m → Sections (equations (R := R) g).object.space ⊤)
    (hf : ∀ i, (equations (R := R) g).restriction ⊤ (f i) = s i)

include hf in
theorem value_lifts (p : (equations (R := R) g).base) (i : Fin m) :
    atPointValue R p.val (f i) = atPointValue (equations g).object p (s i) := by
  rw [← hf]
  exact ((equations g).value_restrict (U := ⊤) ⟨p,trivial⟩ (f i)).symm

include hf in
theorem joint_zeros :
    ZeroSet (R := R) (Fin.append g f) =
      (equations g).j '' ZeroSet (R := (equations g).object) s := by
  ext y
  rw [in_zeros]
  constructor
  · intro h
    have hy : y ∈ (equations g).support :=
      (DefiningIdeal.generated_support _ _).mpr fun k ↦ by
        simpa only [Fin.append_left,atPointValue] using h (Fin.castAdd m k)
    refine ⟨⟨y,hy⟩,(in_zeros _ _).mpr fun i ↦ ?_,rfl⟩
    refine (value_lifts g f s hf ⟨y,hy⟩ i).symm.trans ?_
    simpa only [Fin.append_right] using h (Fin.natAdd n i)
  rintro ⟨p,hp,rfl⟩ k
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [Fin.append_left]
    exact (DefiningIdeal.generated_support g p.val).mp p.property i
  intro i
  rw [Fin.append_right]
  exact (value_lifts g f s hf p i).trans ((in_zeros _ _).mp hp i)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
