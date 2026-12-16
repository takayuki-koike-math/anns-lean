module

public import ANNS.ChapterII.FlatSequenceHomogeneous

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Linear action of a parameter space of chain maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open NonnegativeCohomology
variable {C D : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (ε : ∀ n,D n →ₗ[ℂ] D (n+1)) (hε : ∀ n x,ε (n+1) (ε n x)=0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (m : V → ∀ n,C n →ₗ[ℂ] D n)
    (hm : ∀ v n x,m v (n+1) (δ n x)=ε n (m v n x))

def inducedLinear (q : ℕ)
    (ha : ∀ u v z, m (u+v) q z = m u q z + m v q z)
    (hs : ∀ a : ℂ, ∀ u z, m (a • u) q z = a • m u q z) :
    V →ₗ[ℂ] (Cohomology δ hδ q →ₗ[ℂ] Cohomology ε hε q) where
  toFun v := cohomologyMap δ hδ ε hε (m v) (hm v) q
  map_add' u v := LinearMap.ext
    (cohomology_add δ hδ ε hε (m u) (hm u) (m v) (hm v) _ (hm (u+v)) q (ha u v))
  map_smul' a u := LinearMap.ext
    (cohomology_smul δ hδ ε hε (m u) (hm u) _ (hm (a • u)) a q (hs a u))

end ANNS.ChapterII.LocalDeRham.LinearPull
