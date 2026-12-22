module

public import ANNSUedaBridge.FiniteModelArrow

/-! # ANNS IV.2.1, 3. Compatibility with the transition maps of the closed jets -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

open JetStage
variable {m n : ℕ}

theorem finiteMap_natural (f : A ⟶ B) (h : m ≤ n) :
    JetStage.inclusion A.I h ≫ finiteMap f n = finiteMap f m ≫ JetStage.inclusion B.I h := by
  apply (cancel_mono (B.jetIn n)).mp
  rw [Category.assoc,finiteMap_over,← act_pre,Category.assoc]
  have e : JetStage.inclusion B.I h ≫ B.jetIn n = B.jetIn m := inclusion_over _ _
  rw [e,finiteMap_over]
  exact act_congr _ _ _ (inclusion_over A.I h)

/-- Regard all finite maps induced by the same germ as one transformation. -/
def towerMap (f : A ⟶ B) : spaces A.I ⟶ spaces B.I where
  app n := finiteMap f n
  naturality _ _ i := finiteMap_natural f i.le

theorem towerMap_id (A : ANM) : towerMap (𝟙 A) = 𝟙 (spaces A.I) :=
  NatTrans.ext (funext (fun n => finiteMap_id n A))

theorem towerMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    towerMap (f ≫ g) = towerMap f ≫ towerMap g :=
  NatTrans.ext (funext (fun n => finiteMap_comp f n g))

def finiteTower : ANM ⥤ (ℕ ⥤ LocRingSpC) where
  obj A := spaces A.I
  map := towerMap
  map_id := towerMap_id
  map_comp := towerMap_comp

/-- Proposition IV.2.3, with its stated codomain of complex spaces. -/
def proposition_2_3 (n : ℕ) : ANM ⥤ CpxSp where
  obj A := A.jet n
  map f := ObjectProperty.homMk (finiteMap f n)
  map_id A := CpxSp.inclusion.map_injective (finiteMap_id n A)
  map_comp f g := CpxSp.inclusion.map_injective (finiteMap_comp f n g)

theorem proposition_2_3_map (n : ℕ) (f : A ⟶ B) :
    ((proposition_2_3 n).map f).hom = finiteMap f n := rfl

def finiteTransition (h : m ≤ n) : proposition_2_3 m ⟶ proposition_2_3 n where
  app A := ObjectProperty.homMk (JetStage.inclusion A.I h)
  naturality _ _ f := CpxSp.inclusion.map_injective (finiteMap_natural f h).symm

end ANM
end
end ANNS.ChapterIV