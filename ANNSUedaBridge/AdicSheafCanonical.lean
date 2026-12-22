module

public import ANNSUedaBridge.AdicSheafIso

/-! # ANNS IV.6.1–4 and IV.6.15. Proposition IV.2.23 for arbitrary coherent ideals with the same support -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Model

/-- The local comparison of topologies for the same zero set. -/
theorem finer (p : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support) : Finer J D :=
  at_point p hj.1 hd.1 e.ge

/-- IV.2.23. The isomorphism is defined for any specified common center
C and in particular on the shared support. The construction commutes
with restriction and with the maps from the ambient structure sheaf. -/
def proposition_2_23 (p : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support) (C : Set R.space) :
    completed J C ≅ completed D C :=
  iso (finer p hj hd e) (finer p hd hj e.symm) C

theorem proposition_2_23_over (p : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support) {B : Opens R.space} (t : ∀ y : U,y.val.val ∈ B)
    (s : Ringed.Sections R.space B) :
    (proposition_2_23 p hj hd e C).hom.hom.app (op U) (fromOpen J t s) = fromOpen D t s :=
  convert_open (finer p hj hd e) t s

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
