module

public import ANNSUedaBridge.FormalCylinderSections
public import Mathlib.Topology.Sheaves.Functors

/-! # ANNS IV.2.10. The power series sheaf as the structure sheaf of the formal neighborhood -/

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
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open TopCat

def projection (U : Opens (E d)) (r : ℕ) : TopCat.of (Center U r) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨project U r,project_cont U r⟩

def presheaf (U : Opens (E d)) (r : ℕ) : (TopCat.of U).Presheaf CommRingCat.{0} where
  obj V := CommRingCat.of (Series V.unop r)
  map i := CommRingCat.ofHom (restrictSeries r i.unop)
  map_id V := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact MvPowerSeries.ext fun _ => rfl
  map_comp i j := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact MvPowerSeries.ext fun _ => rfl

abbrev directImage (U : Opens (E d)) (r : ℕ) :=
  (TopCat.Sheaf.pushforward CommRingCat (projection U r)).obj
    (space U r).space.sheaf

def presheafIso (U : Opens (E d)) (r : ℕ) :
    presheaf U r ≅ (directImage U r).obj :=
  NatIso.ofComponents (fun V => (sections V.unop r).toCommRingCatIso) (by
    intro V W i
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact (sections_natural s i.unop).symm)

/-- On V the ring is O_U(V)[[w₁,…,wᵣ]]. The maps restrict all coefficients. -/
def sheaf (U : Opens (E d)) (r : ℕ) : (TopCat.of U).Sheaf CommRingCat.{0} :=
  ⟨presheaf U r,TopCat.Presheaf.isSheaf_of_iso (presheafIso U r).symm
    (directImage U r).property⟩

def sheafIso (U : Opens (E d)) (r : ℕ) :
    sheaf U r ≅ directImage U r :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of U))
    CommRingCat).preimageIso (presheafIso U r)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
