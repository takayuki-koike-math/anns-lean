module

public import Oka.AbOverAdjoint

/-! Cohomology with a change of both space and coefficients. -/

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

def map (q : ℕ) : F.H q →+ G.H q where
  toFun x := Sheaf.H.map (adjoint i v) q (CohomologyPull.pull i F q x)
  map_zero' := by simp
  map_add' x y := by simp

theorem onSections_formula (x : F.H 0) :
    sections G (map i v 0 x) = aa v ⊤ (sections F x) := by
  change sections G (Sheaf.H.map (adjoint i v) 0 (CohomologyPull.pull i F 0 x)) = _
  rw [sections_natural,CohomologyPull.zero]
  exact evaluate i v (sections F x)

theorem natural (q : ℕ) (a : F ⟶ F₁) (b : G ⟶ G₁) (w : F₁ ⟶ (directAb i).obj G₁)
    (e : a ≫ w = v ≫ (directAb i).map b) (x : F.H q) :
    map i w q (Sheaf.H.map a q x) = Sheaf.H.map b q (map i v q x) := by
  change Sheaf.H.map (adjoint i w) q (CohomologyPull.pull i F₁ q (Sheaf.H.map a q x)) =
    Sheaf.H.map b q (Sheaf.H.map (adjoint i v) q (CohomologyPull.pull i F q x))
  rw [CohomologyPull.natural,← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,
    adjoint_natural i v a b w e]
end Oka.Grauert.AbOver
