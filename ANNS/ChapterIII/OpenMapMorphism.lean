module

public import ANNS.ChapterIII.OpenMapSheaf

/-! # ANNS III.2.71–72. Locality at stalks and compatibility with complex scalars -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

attribute [local instance] Family.immersion
variable (D : Family T R α)

theorem germ_unit (s : Sections R.space U) {x y : R.space} (hx : x ∈ U) (hy : y ∈ U)
    (e : x = y) (a : IsUnit (germAt R hy s)) : IsUnit (germAt R hx s) := by
  subst y
  exact a

theorem Family.at_germ (x : T.space) (hx : D.base x ∈ U) (s : Sections R.space U) :
    D.ringed.hom.stalkMap x (germAt R hx s) =
      germAt T (U := D.pre U) (x := x) hx (D.pull s) :=
  PresheafedSpace.stalkMap_germ_apply D.ringed.hom U x hx s

theorem Family.local_map (x : T.space) : IsLocalHom (D.ringed.hom.stalkMap x).hom := by
  obtain ⟨j,p,rfl⟩ := D.cover x
  constructor
  intro z hz
  obtain ⟨U,hx,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  have hy := (D.pre_iff (U := U) j p).mp hx
  have ht : IsUnit (germAt T (U := D.pre U) (x := (D.i j).val.base p) hx (D.pull s)) :=
    (D.at_germ _ hx s) ▸ hz
  have he : IsUnit (read (D.v j) s p hy) :=
    (D.match_pull s j p hx hy) ▸ ht.map (sharp (D.i j) p)
  exact germ_unit s hx hy (D.fn_on j p) (((D.v j).val.prop p).map_nonunit _ he)

theorem read_scalar (f : T ⟶ R) (x : T.space) (z : ℂ) :
    read f (U := ⊤) (R.scalar z) x trivial = germAt T (x := x) (U := ⊤) trivial (T.scalar z) :=
  (read_app f _ _ trivial).trans (congrArg (germAt T (x := x) (U := ⊤) trivial) (f.property z))

theorem Family.scalar (z : ℂ) : D.pull (U := ⊤) (R.scalar z) = T.scalar z := by
  apply D.pull_eq
  intro j p _ _
  exact (read_scalar _ _ _).trans (read_scalar _ _ _).symm

def Family.map : T ⟶ R := ⟨localMorph D.ringed D.local_map,D.scalar⟩

theorem Family.map_on (j : α) : D.i j ≫ D.map = D.v j := by
  apply read_ext
  · exact ConcreteCategory.hom_ext _ _ (D.fn_on j)
  intro U s p hx hy
  rw [read_comp,read_app]
  exact D.match_pull s j p hx hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
