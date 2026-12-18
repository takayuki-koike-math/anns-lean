module

public import Oka.AnalyticSpacePatchValues
public import Oka.SteinFactorEmbedding

/-! Reduced functions on the product and a local lifting of the reduced product into each chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

abbrev reduced (X Z : AnalyticSpace) := ReducedProduct.space X.atlas Z.atlas
abbrev functions (X Z : AnalyticSpace) := Cartesian.product X.atlas Z.atlas

def hol (C : ProductPatch X Z) :
    Grauert.Map C.source.A (functions X Z) C.base :=
  pairMap X.atlas Z.atlas C.source.atlas C.fst.hol C.snd.hol

theorem back (l : P ≤ C.domain) :
    ∃ k : OpenPart.space (X := reduced X Z) P ⟶ C.source,
      ∀ x : P, C.base (k.base x) = x.val := by
  let m := OpenPart.inclusion (X := reduced X Z) P
  let a := m ≫ ReducedProduct.left X.atlas Z.atlas ≫ redMap X
  let b := m ≫ ReducedProduct.right X.atlas Z.atlas ≫ redMap Z
  obtain ⟨k,p,q⟩ := C.exists_lift a b (fun y => l y.property)
  exact ⟨k,fun y => Prod.ext (base_apply p y) (base_apply q y)⟩

theorem reduced_section (s : Coeff (sheaf X Z) P) :
    ∃ a : Coeff (functions X Z).R P, ∀ p : P, (functions X Z).ev p a = residue p s := by
  apply SteinFactor.local_glue
  intro p
  let i := p.val
  let Q := P ⊓ (chart i).domain
  have l : Q ≤ P := inf_le_left
  obtain ⟨k,h⟩ := back (C := chart i) (P := Q) inf_le_right
  have m (x : Q) : k.base x ∈ (chart i).region P := by
    change (chart i).base (k.base x) ∈ P
    rw [h]
    exact l x.property
  obtain ⟨a,d⟩ := OpenPart.pull_section (X := reduced X Z) Q k m (view i P s)
  refine ⟨Q,l,⟨p.property,chart_mem i⟩,a,fun y => ?_⟩
  let j := OpenPart.inclusion (X := reduced X Z) Q
  exact (eval_germ (reduced X Z).T y.property a).symm.trans
    ((j.residue y _).symm.trans ((congrArg ((OpenPart.space (X := reduced X Z) Q).residue y) (d y)).trans
      ((k.residue y _).trans (residue_view (i := i) ⟨_,m y⟩ _ (h y) s))))
end ProductPatch
end Oka.Grauert.AnalyticSpace
