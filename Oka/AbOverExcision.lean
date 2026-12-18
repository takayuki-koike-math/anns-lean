module

public import Oka.AbOverDelta

/-! An isomorphism on coefficients along a homeomorphism gives a bijection in every degree. -/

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

theorem supported (e : Function.Surjective i) (F : AbSheaf Y) : Supported i F := by
  intro W h t
  refine rr_eq F (fun _ : Empty => W) (fun _ => le_rfl) ?_ t 0 (fun a => a.elim)
  intro y hy
  obtain ⟨x,rfl⟩ := e y
  exact (h x hy).elim

theorem bijective [T2Space X] (t : Topology.IsClosedEmbedding i) (s : Supported i F)
    [IsIso (adjoint i v)] (q : ℕ) : Function.Bijective (map i v q) := by
  let e := (ClosedSupport.cohomology t s q).trans (isoH (asIso (adjoint i v)) q)
  have eq : ⇑(map i v q) = ⇑e := by
    funext x
    change Sheaf.H.map (adjoint i v) q (CohomologyPull.pull i F q x) = _
    rw [CohomologyPull.excision i q t s]
    rfl
  rw [eq]
  exact e.bijective

theorem homeomorph [T2Space X] (t : Topology.IsClosedEmbedding i) (e : Function.Surjective i)
    [IsIso (adjoint i v)] (q : ℕ) : Function.Bijective (map i v q) :=
  bijective i v t (supported i e F) q
end Oka.Grauert.AbOver
