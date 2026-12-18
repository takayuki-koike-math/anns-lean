module

public import Oka.AbOverExcision

/-! An explicit cohomology equivalence for the direct image by a homeomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CohomologyPull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}

/-- An explicit isomorphism, with the same convention for signs as pullback. -/
def fromDirect [T2Space X] (t : Topology.IsClosedEmbedding i) (s : Function.Surjective i)
    (G : AbSheaf X) (q : ℕ) : ((directAb i).obj G).H q ≃+ G.H q := by
  let _ := ClosedSupport.full t
  let _ := ClosedSupport.faithful t
  let w := 𝟙 ((directAb i).obj G)
  have : IsIso (adjoint i w) := by
    change IsIso ((ClosedSupport.inverseImage i).map w ≫ (ClosedSupport.adjunction i).counit.app _)
    infer_instance
  exact AddEquiv.ofBijective (map i w q) (homeomorph i w t s q)

theorem fromDirect_formula [T2Space X] (t : Topology.IsClosedEmbedding i)
    (s : Function.Surjective i) (q : ℕ) (a : G ⟶ G₁) (x : F.H q) :
    fromDirect i t s G₁ q (Sheaf.H.map (v ≫ (directAb i).map a) q x) =
      Sheaf.H.map a q (map i v q x) :=
  natural i v q _ a (𝟙 _) (Category.comp_id _) x
end Oka.Grauert.AbOver
