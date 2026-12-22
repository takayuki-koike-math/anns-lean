module

public import ANNSUedaBridge.FormalColimitUniqueness

/-! # ANNS IV.2.25. The formal space as a colimit in locally ringed complex spaces -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

/-- The canonical cocone of finite neighborhoods is colimiting over ℂ.
The proof uses neither coherence nor compactness. -/
def isColimit (J : DefiningIdeal R) : IsColimit (cocone J) where
  desc s := desc s
  fac s n := fac s n
  uniq s u h := unique s (u:=u) h

theorem hom_ext {u v : object J ⟶ S}
    (h : ∀ n, projectMap J n ≫ u = projectMap J n ≫ v) : u = v :=
  (isColimit J).hom_ext h

theorem existsUnique (s : Cocone (spaces J)) :
    ∃! u : object J ⟶ s.pt, ∀ n, projectMap J n ≫ u = leg s n :=
  ⟨desc s,fac s,fun _ h => unique s h⟩

variable {I : DefiningIdeal S} {K : DefiningIdeal T}

/-- Pass a transformation of finite towers to the completed spaces. -/
def induce (f : spaces J ⟶ spaces I) : object J ⟶ object I :=
  (isColimit J).map (cocone I) f

theorem induce_fac (f : spaces J ⟶ spaces I) (n : ℕ) :
    projectMap J n ≫ induce f = f.app n ≫ projectMap I n :=
  (isColimit J).ι_map (cocone I) f n

theorem induce_id (J : DefiningIdeal R) :
    induce (𝟙 (spaces J)) = 𝟙 (object J) := by
  apply hom_ext
  intro n
  rw [induce_fac,NatTrans.id_app,Category.id_comp,Category.comp_id]

theorem induce_comp (f : spaces J ⟶ spaces I) (g : spaces I ⟶ spaces K) :
    induce (f ≫ g) = induce f ≫ induce g := by
  apply hom_ext
  intro n
  rw [induce_fac,NatTrans.comp_app,← Category.assoc _ (induce f),
    induce_fac,Category.assoc,Category.assoc,induce_fac]

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
