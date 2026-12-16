module

public import ANNS.ChapterII.SectionsAtInfinity

/-! # ANNS II.3.72. The short exact sequence of complexes on a flabby resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactSequence

open MayerVietoris HomologicalComplex

variable [T2Space X]

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev system := ((familyFunctor R).mapHomologicalComplex _).obj K
abbrev atEnd := ((atInfinity R).mapHomologicalComplex _).obj K

def toEnd : onOpen R K ⊤ ⟶ atEnd R K :=
  ((germ R).mapHomologicalComplex _).app K

def seq := ShortComplex.mk (LocalSequence.includeComplex R (Supports.compact X) K)
    (toEnd R K) (by
      ext n : 1
      exact zero R (K.X n))

theorem seq_exact (hf : ∀ i, IsFlabby R (K.X i)) : (seq R K).ShortExact :=
  (shortExact_iff_degreewise_shortExact _).mpr fun n ↦ row_exact R _ (hf n)

variable {K} {L : CochainComplex (SheafOfModules.{u} R) ℕ} (φ : K ⟶ L)

abbrev systemMap := ((familyFunctor R).mapHomologicalComplex _).map φ
abbrev endMap := ((atInfinity R).mapHomologicalComplex _).map φ

def seqMap : seq R K ⟶ seq R L where
  τ₁ := ((LocalSequence.supportedAb R (Supports.compact X)).mapHomologicalComplex _).map φ
  τ₂ := onOpenMap R φ ⊤
  τ₃ := endMap R φ
  comm₁₂ := ((LocalSequence.inclusion R (Supports.compact X)).mapHomologicalComplex _).naturality φ
  comm₂₃ := ((germ R).mapHomologicalComplex _).naturality φ

variable (K)
def stage (C : Compacts X) (n : ℕ) :
    ((system R K).homology n).obj C ≅ H R K (outside C) n :=
  (((system R K).sc n).mapHomologyIso ((evaluation _ _).obj C)).symm

def commute (n : ℕ) : colimit ((system R K).homology n) ≅ (atEnd R K).homology n :=
  (((system R K).sc n).mapHomologyIso colim).symm

theorem transition {C D : Compacts X} (i : C ⟶ D) (n : ℕ) :
    ((system R K).homology n).map i ≫ (stage R K D n).hom =
      (stage R K C n).hom ≫ homologyMap (restrictComplex R K (reverse i)) n := by
  have h := NatTrans.app_homology ((evaluation (Compacts X) AddCommGrpCat.{u}).map i)
    ((system R K).sc n)
  apply (cancel_mono (stage R K D n).inv).mp
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.assoc]
  exact h

end CompactSequence

end SheafModules

end ANNS.ChapterII
