module

public import ANNS.ChapterI.SubcomplexPreimageIso
public import ANNS.ChapterI.IntegralSimplicialCohomologyFunctor

/-! # Actual cohomology restriction to a contained subcomplex

The relative inverse-image inclusion and the direct inclusion induce
the same map after the explicit simplex-wise identification.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialSubcomplex
open ANNS.SimplicialSubcomplex
open ANNS.Integral.SimplicialCochains

universe u v
variable {X : SSet.{u}} (A B : X.Subcomplex) (h : B ≤ A)

theorem inclusion_bijective_of_preimage (F : Type v) [AddCommGroup F] (q : ℕ)
    (hrel : Function.Bijective (cohomologyPullback F (B.preimage A.ι).ι q)) :
    Function.Bijective (cohomologyPullback F (SSet.Subcomplex.homOfLE h) q) := by
  apply cohomologyPullback_bijective_of_square F (preimageIso A B h).symm (Iso.refl (A : SSet))
    (SSet.Subcomplex.homOfLE h) (B.preimage A.ι).ι _ q hrel
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end ANNS.Integral.SimplicialSubcomplex
