module

public import ANNS.ChapterIII.ParallelTotal

/-! # ANNS III.2.71–72. The coproduct mapping property for complex ringed spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

def Family.join (f : ∀ i, P.obj i ⟶ T) : P.total ⟶ T := by
  let u := descend P.obj (fun i => (f i).val)
  refine ⟨u,?_⟩
  intro z
  apply TopCat.Presheaf.section_ext P.total.space.sheaf ⊤
  intro x _
  obtain ⟨i,p,rfl⟩ := P.covered x
  exact open_germ (P.enter i) p
    ((OverBase.constants u (leg P.obj i) (f i) (descend_leg _ (fun i => (f i).val) i) z).trans
      ((P.enter i).property z).symm)

theorem Family.enter_join (f : ∀ i, P.obj i ⟶ T) (i : ι) :
    P.enter i ≫ P.join f = f i :=
  Subtype.ext (descend_leg _ (fun i => (f i).val) i)

theorem Family.desc (f : ∀ i, P.obj i ⟶ T) : ∃! u : P.total ⟶ T, ∀ i, P.enter i ≫ u = f i :=
  ⟨P.join f,P.enter_join f,fun _ h => P.ext fun i => (h i).trans (P.enter_join f i).symm⟩

def Family.map (f : ∀ i, P.obj i ⟶ Q.obj i) : P.total ⟶ Q.total :=
  P.join fun i => f i ≫ Q.enter i

theorem Family.enter_map (f : ∀ i, P.obj i ⟶ Q.obj i) (i : ι) :
    P.enter i ≫ P.map Q f = f i ≫ Q.enter i :=
  P.enter_join _ _

theorem Family.map_point (f : ∀ i, P.obj i ⟶ Q.obj i) (i : ι) (p : (P.obj i).space) :
    (P.map Q f).val.base ((P.enter i).val.base p) = (Q.enter i).val.base ((f i).val.base p) :=
  map_comp _ _ (P.enter_map Q f i) p

theorem Family.map_id : P.map P (fun _ => 𝟙 _) = 𝟙 P.total := by
  apply P.ext
  intro i
  rw [P.enter_map,Category.comp_id,Category.id_comp]

theorem Family.map_comp (H : Family ι L)
    (f : ∀ i, P.obj i ⟶ Q.obj i) (g : ∀ i, Q.obj i ⟶ H.obj i) :
    P.map Q f ≫ Q.map H g = P.map H (fun i => f i ≫ g i) := by
  apply P.ext
  intro i
  rw [← Category.assoc,P.enter_map,Category.assoc,Q.enter_map,P.enter_map,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
