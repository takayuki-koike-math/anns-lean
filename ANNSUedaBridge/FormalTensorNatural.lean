module

public import ANNSUedaBridge.FormalTensorBijective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # ANNS IV.2.19. The natural transformation and the isomorphism on coherent analytic sheaves -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

theorem tensor_natural (J : DefiningIdeal R) (f : M ⟶ N) :
    (pull J).map f ≫ tensorHom J N = tensorHom J M ≫ morphism J f :=
  (Modules.proposition_3_99_ii (ambient J)).homEquiv_naturality_right_square f
    (unit J N) (unit J M) (morphism J f) (unit_natural J f)

def comparison (J : DefiningIdeal R) : pull J ⟶ completion J where
  app M := tensorHom J M
  naturality _ _ := tensor_natural J

/-- ANNS IV.2.19, second assertion. The source is the module pullback
of II.3.99 along the inclusion of the formal space. -/
def tensorIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    (pull J).obj M ≅ sheaf J M := by
  have := tensor_isIso h hj hm
  exact asIso (tensorHom J M)

theorem tensorIso_hom (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    (tensorIso h hj hm).hom = tensorHom J M := rfl

/-- The full subcategory in the naturality statement of IV.2.19. -/
def coherentModules (R : LocRingSpC) : ObjectProperty (Sh R) := fun M => Coherent M

def tensorNatIso (h : IsComplexSpace R) (hj : J.IsCoherent) :
    (coherentModules R).ι ⋙ pull J ≅ (coherentModules R).ι ⋙ completion J :=
  NatIso.ofComponents (fun M => tensorIso h hj (M := M.obj) M.property)
    (fun f => tensor_natural J f.hom)

theorem tensor_at (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (p : J.base) (b : p.val ∈ B) (s : Coherence.Sec M B) (a : LocalRing (object J) p) :
    atMap (R:=object J) (tensorIso h hj hm).hom p
      (a • pulled J M p (atGerm M b s)) = a • Division.secGerm J M p b (expand J M B s) := by
  rw [map_smul]
  exact congrArg (fun z : At (sheaf J M) p => a • z) (expanded_germ J p b s)


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
