module

public import ANNS.ChapterII.RingedAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # II.3.103. Local freeness and finite rank

A single local basis is required to witness freeness and finiteness simultaneously.
The rank is fixed only in `Rank`. Mathlib's definition corresponds to Stacks 01C6.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}

abbrev LocallyFree (M : Mod X) := M.IsLocallyFree

def FiniteLocallyFree (M : Mod X) : Prop :=
  ∃ q : LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧ q.IsFiniteType

def Rank (M : Mod X) (r : ℕ) : Prop :=
  ∃ q : LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧ ∀ i : q.I,
    Nonempty ((q.generators i).I ≃ Fin r)

abbrev Invertible (M : Mod X) := Rank M 1

variable {M : Mod X}

theorem definition_3_103 :
    LocallyFree M ↔ ∃ q : LocalGeneratorsData.{u} M, ∀ i, IsIso (q.generators i).π := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,hq.isIso⟩
  · rintro ⟨q,hq⟩
    constructor
    use q
    constructor
    assumption

theorem Rank.finite {r : ℕ} (h : Rank M r) : FiniteLocallyFree M := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨q,hq,?_⟩
  constructor
  intro i
  constructor
  exact Finite.of_equiv (Fin r) (e i).some.symm

theorem FiniteLocallyFree.locallyFree (h : FiniteLocallyFree M) : LocallyFree M := by
  obtain ⟨q,hq,_⟩ := h
  constructor
  use q

theorem FiniteLocallyFree.finiteType (h : FiniteLocallyFree M) : M.IsFiniteType := by
  obtain ⟨q,_,hq⟩ := h
  constructor
  use q

theorem quasicoherent (h : LocallyFree M) : M.IsQuasicoherent := by
  let : M.IsLocallyFree := h
  infer_instance

theorem free_rank (I : Type u) {r : ℕ} (e : I ≃ Fin r) :
    Rank (X := X) (free I) r :=
  ⟨(free.generatingSections I).localGeneratorsData, inferInstance, fun _ ↦ ⟨e⟩⟩

def localBasis (q : LocalGeneratorsData.{u} M) [q.IsLocallyFreeData] (i : q.I) :
    M.over (q.X i) ≅ free (q.generators i).I :=
  (asIso (q.generators i).π).symm

end Modules
end ANNS.ChapterII.Ringed
