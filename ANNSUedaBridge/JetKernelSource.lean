module

public import ANNSUedaBridge.JetCohomologyProposition
public import ANNS.ChapterII.CompactNeighborhood

/-! # ANNS IV.2.29. The source of (282) and the natural restriction maps -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}


/-- A representative of the germ cohomology on the support of J. -/
abbrev onCenter (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :=
  (groups J.base q).obj ((invImage J).obj ((additive R).obj M))

abbrev onFormal (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :=
  (groups J.base q).obj (completed J M)

abbrev onJet (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :=
  (jets J M q).obj (op n)

/-- The filtered colimit over all neighborhoods of the reduced center,
using the additive sheaf of the given representative. -/
abbrev neighborhoodGroups (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :=
  Along.system (X := R.space.toTopCat) J.support ((additive R).obj M) q

def analyticIso (h : IsComplexSpace R) (k : IsCompact J.support) (M : Sh R) (q : ℕ) :
    colimit (neighborhoodGroups J M q) ≅ onCenter J M q := by
  let _ := h.hausdorff
  exact Along.neighborhoodIso (X := R.space.toTopCat) k ((additive R).obj M) q

/-- The two homomorphisms (282), in the center presentation. -/
def rho (J : DefiningIdeal R) (M : Sh R) (q n : ℕ) :
    onCenter J M q ⟶ onJet J M q n :=
  (groups J.base q).map ((invImage J).map ((additive R).map (Powers.proj J M n)))

def rhoHat (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    onCenter J M q ⟶ onFormal J M q :=
  (groups J.base q).map (restrictionMap J M)

def coefficient (A : ANM) {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    onFormal A.I F q ⟶ onJet A.I F q n :=
  (groups A.I.base q).map
    ((Powers.analyticCone A.complex A.coherent hF).π.app (op n))

theorem rhoHat_coefficient (A : ANM) {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    rhoHat A.I F q ≫ coefficient A hF q n = rho A.I F q n := by
  rw [rhoHat,coefficient,← Functor.map_comp,Powers.projection_of_restriction]
  rfl

end JetCohomology
end ANNS.ChapterIV.SteinLimit
