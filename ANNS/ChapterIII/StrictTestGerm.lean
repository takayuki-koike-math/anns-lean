module

public import ANNS.ChapterIII.StrictTestDense

/-! # ANNS III.2.71–72. Comparing maps out of spaces with nilpotents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

/-- A local section read through a morphism. -/
def read (f : T ⟶ R) (s : Sections R.space U) (y : T.space)
    (hy : f.val.base y ∈ U) : LocalRing T y :=
  sharp f y (germAt R hy s)

theorem read_congr (e : f = g) (s : Sections R.space U) (y : T.space)
    (hy : f.val.base y ∈ U) (hy' : g.val.base y ∈ U) :
    read f s y hy = read g s y hy' := by subst g; rfl

theorem read_comp (ρ : S ⟶ T) (f : T ⟶ R) (s : Sections R.space U) (z : S.space)
    (hz : (ρ ≫ f).val.base z ∈ U) :
    read (ρ ≫ f) s z hz = sharp ρ z (read f s (ρ.val.base z) hz) := by
  unfold read
  rw [sharp_comp]
  rfl

theorem read_app (f : T ⟶ R) (s : Sections R.space U) (y : T.space)
    (hy : f.val.base y ∈ U) :
    read f s y hy = germAt T (U := (Opens.map f.val.base).obj U) (x := y) hy
      (f.val.c.app (op U) s) :=
  PresheafedSpace.stalkMap_germ_apply f.val.toHom U y hy s

theorem read_ext (hb : f.val.base = g.val.base)
    (he : ∀ (U : Opens R.space) (s : Sections R.space U) (y : T.space)
      (hy : f.val.base y ∈ U) (hy' : g.val.base y ∈ U), read f s y hy = read g s y hy') :
    f = g := by
  apply Subtype.ext
  apply ClosedEmbedding.ext _ _ hb
  intro y
  suffices hh : ∀ (z w : R.space) (_ : z = w)
      (a : R.space.presheaf.stalk z ⟶ T.space.presheaf.stalk y)
      (b : R.space.presheaf.stalk w ⟶ T.space.presheaf.stalk y),
      (∀ (U : Opens R.space) (s : Sections R.space U) (hz : z ∈ U) (hw : w ∈ U),
        a (germAt R hz s) = b (germAt R hw s)) → HEq a b by
    exact hh _ _ (ConcreteCategory.congr_hom hb y) _ _ (fun U s => he U s y)
  rintro z _ rfl a b hm
  apply heq_of_eq
  apply CommRingCat.hom_ext
  ext s
  obtain ⟨U,hu,t,rfl⟩ := R.space.presheaf.exists_germ_eq s
  exact hm U t hu hu

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
