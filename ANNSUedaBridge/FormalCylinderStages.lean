module

public import ANNSUedaBridge.FormalCylinderRadical

/-! # ANNS IV.2.10. Finite thickenings of the zero section and their inverse system -/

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

open FormalSpace JetStage

/-- The ordinary complex space cut out by the normal ideal to power n+1. -/
abbrev orderSpace (U : Opens (E d)) (r n : ℕ) :=
  (thick (equations U r) n).object

theorem order_complex (U : Opens (E d)) (r n : ℕ) :
    IsComplexSpace (orderSpace U r n) :=
  jet_complex (complex U r) (coherent U r) n

/-- The comparison respects all closed immersions between successive or
non-successive thickenings. -/
def finiteSystem (U : Opens (E d)) (r : ℕ) :
    spaces (Intrinsic.ideal (space U r)) ≅ spaces (equations U r) :=
  stageIso (complex U r) (coherent U r) ≪≫
    eqToIso (congrArg (fun J : DefiningIdeal (ambient U r) => spaces J) (reduced U r))

def finiteStage (U : Opens (E d)) (r n : ℕ) :
    Intrinsic.stage (space U r) n ≅ orderSpace U r n :=
  (finiteSystem U r).app n

theorem finite_natural (U : Opens (E d)) (r : ℕ) {m n : ℕ} (e : m ≤ n) :
    JetStage.inclusion (Intrinsic.ideal (space U r)) e ≫ (finiteStage U r n).hom =
      (finiteStage U r m).hom ≫ JetStage.inclusion (equations U r) e :=
  (finiteSystem U r).hom.naturality (homOfLE e)

theorem finite_kernel (p : Center U r) (n : ℕ) :
    RingHom.ker (reduction (equations U r) p n) =
      vanishingIdeal (equations U r) p ^ (n+1) :=
  kernel_intrinsic_eq (complex U r) (coherent U r) p (radical_on p) n

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
