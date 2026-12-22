module

public import ANNSUedaBridge.FiniteJetLift

/-! # ANNS IV.2.21–22. Universal property of the completed sheaf in the category of sheaves of commutative rings -/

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
namespace JetStage


open CategoryTheory.Limits

variable (s : Cone (diagram J C))

def lift : s.pt ⟶ Model.completed J C :=
  ⟨{app := fun V => CommRingCat.ofHom (liftRing s V.unop)
    naturality := by
      intro A B i
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      apply jointly_injective (J:=J) (U:=B.unop)
      intro n
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        ((s.π.app (op n)).hom.naturality i)) a}⟩

theorem lift_projection (n : ℕᵒᵖ) : lift s ≫ (cone J C).π.app n = s.π.app n := rfl

theorem lift_unique (f : s.pt ⟶ (cone J C).pt)
    (w : ∀ n, f ≫ (cone J C).π.app n = s.π.app n) : f = lift s := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply jointly_injective (J:=J) (U:=U.unop)
  intro n
  exact congrArg (fun k : s.pt ⟶ (diagram J C).obj (op n) => k.hom.app U a) (w (op n))

/-- IV.2.21–22: inverse limit on the center, without exchanging a stalk
with the infinite inverse limit. -/
def isLimit (J : DefiningIdeal R) (C : Set R.space) : IsLimit (cone J C) where
  lift := lift
  fac := lift_projection
  uniq := lift_unique

def completionIso (J : DefiningIdeal R) (C : Set R.space) :
    Model.completed J C ≅ limit (diagram J C) :=
  (isLimit J C).conePointUniqueUpToIso (limit.isLimit _)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
