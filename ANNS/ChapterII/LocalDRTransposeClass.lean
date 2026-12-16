module

public import ANNS.ChapterII.LocalDRTranspose
public import ANNS.ChapterI.IntegerCurrentRepresentatives

/-! # ANNS II.3.65, II.3.73. Naturality of the passage from signed geometric currents to unsigned current classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

namespace Transpose
open ContinuousDualComplex
universe u
variable {C D : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    [∀ p,TopologicalSpace (C p)] [∀ p,ContinuousConstSMul ℂ (C p)]
    [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    [∀ p,TopologicalSpace (D p)] [∀ p,ContinuousConstSMul ℂ (D p)]
    (d : ∀ p,C p →L[ℂ] C (p+1)) (δ : ∀ p,D p →L[ℂ] D (p+1))
    (hd : ∀ p,(d (p+1)).comp (d p)=0) (hδ : ∀ p,(δ (p+1)).comp (δ p)=0)

variable (f : ∀ p,C p →L[ℂ] D p) (hf : ∀ p η,δ p (f p η)=f (p+1) (d p η))

theorem unsigned_map (n p q : ℕ) (h : (n : ℤ)-p=q)
    (z : NonnegativeCohomology.cycles (IntegerCochain.d (integerComplex δ hδ n)) q) :
    integerUnsignedEquivAt d hd n p q h
      ((HomologicalComplex.homologyMap (integerMap d δ hd hδ f hf n) q).hom
        (IntegerCochain.homologyClass (integerComplex δ hδ n) q z)) =
      cohomologyMap d δ hd hδ f hf p
        (integerUnsignedEquivAt δ hδ n p q h
          (IntegerCochain.homologyClass (integerComplex δ hδ n) q z)) := by
  let K := integerComplex δ hδ n
  let L := integerComplex d hd n
  let φ := integerMap d δ hd hδ f hf n
  let y := IntegerCochain.map φ q z.val
  have hy : L.d q ((q : ℤ)+1) y = 0 := by
    rw [← Nat.cast_succ]
    change IntegerCochain.d L q (IntegerCochain.map φ q z.val) = 0
    rw [← IntegerCochain.map_d,z.property,map_zero]
  have hz : K.d q ((q : ℤ)+1) z.val = 0 := by rw [← Nat.cast_succ]; exact z.property
  have hh : IntegerCochain.homologyClass K q z =
      (K.homologyπ q).hom (K.cyclesMk z.val ((q : ℤ)+1) (by simp) hz) := by
    unfold IntegerCochain.homologyClass
    simp only [Nat.cast_succ]
  rw [hh,ModuleHomologyRepresentatives.homologyMap_cyclesMk K q ((q : ℤ)+1)
    (by simp) L φ z.val hz y hy rfl]
  rw [integerUnsignedEquivAt_cyclesMk,integerUnsignedEquivAt_cyclesMk,cohomologyMap_classOf]
  congr 1
  exact Subtype.ext (integerMap_object d δ hd hδ f hf n p q h z.val)

end Transpose

end ANNS.ChapterII.LocalDeRham
