module

public import ANNSUedaBridge.ClosedSteinSeparated

/-! # ANNS IV.2.17. Transport of a cyclic sheaf along an isomorphism over the base -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

variable {f : S ⟶ R} {g : T ⟶ R}

def pass (u : T ⟶ S) (w : u ≫ f = g) : direct f ⟶ direct g :=
  again f u ≫ eqToHom (congrArg direct w)

theorem pass_eq (u : T ⟶ S) (w : u ≫ f = g) :
    restrictScalars f ≫ pass u w = restrictScalars g := by
  subst g
  simpa only [pass,eqToHom_refl,Category.comp_id] using again_comp f u

/-- The equation over R fixes the induced isomorphism uniquely. -/
def directIso (hf : ClosedEmbedding.Presentation f) (hg : ClosedEmbedding.Presentation g)
    (u : T ≅ S) (w : u.hom ≫ f = g) : direct f ≅ direct g where
  hom := pass u.hom w
  inv := pass u.inv (show u.inv ≫ g = f from by rw [← w,u.inv_hom_id_assoc])
  hom_inv_id := by
    let := restrict_epi hf
    rw [← cancel_epi (restrictScalars f),← Category.assoc,pass_eq,pass_eq,Category.comp_id]
  inv_hom_id := by
    let := restrict_epi hg
    rw [← cancel_epi (restrictScalars g),← Category.assoc,pass_eq,pass_eq,Category.comp_id]

theorem directIso_eq (hf : ClosedEmbedding.Presentation f) (hg : ClosedEmbedding.Presentation g)
    (u : T ≅ S) (w : u.hom ≫ f = g) :
    restrictScalars f ≫ (directIso hf hg u w).hom = restrictScalars g :=
  pass_eq u.hom w

theorem include_eq {H K : DefiningIdeal S} (e : H = K) :
    (eqToIso (congrArg DefiningIdeal.object e)).hom ≫ K.inclusionMap = H.inclusionMap := by
  subst K
  simp

theorem powerIso_eq (J D : DefiningIdeal R) (n : ℕ) :
    (powerIso J D n).hom ≫ ambientMap (thick D n) J =
      (thick (imageIdeal J D) n).inclusionMap ≫ J.inclusionMap := by
  rw [powerIso,Iso.trans_hom,Category.assoc]
  change _ ≫ swapMap J (thick D n) ≫ _ = _
  rw [swapMap_comp,ambientMap,← Category.assoc,include_eq (image_thick J D n).symm]


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
