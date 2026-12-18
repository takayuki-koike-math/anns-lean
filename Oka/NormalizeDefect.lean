module

public import Oka.NormalizeCokernel
public import Oka.NormalizeNormalDomain
public import Oka.NormalizeStein

/-! The inclusion of the structure sheaf in the normalization algebra and its cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

abbrev unitMap (A : Functions X) : SheafOfModules.unit A.R ⟶ imageModule A :=
  pullUnit (projectionMap A)

/-- The quotient of weak germs by holomorphic ones. -/
abbrev defect (A : Functions X) := cokernel (unitMap A)

theorem unitMap_surjective :
    Function.Surjective (AtPoint.morph p (unitMap A)) ↔ Function.Surjective (scalarAt A p) := by
  rw [local_surjective]
  constructor
  · intro h z
    obtain ⟨U,_,hu,s,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens X) from trivial)
    obtain ⟨D,j,hd,r,he⟩ := h U hu s
    refine ⟨germ A.R hd r,?_⟩
    rw [scalarAt_germ]
    exact (congrArg (germ (imageRing A) hd) he).trans (StalkRing.restrict (imageRing A) j hd s)
  intro h U hu s
  obtain ⟨x,hx⟩ := h (germ (imageRing A) hu s)
  obtain ⟨D,_,hd,r,rfl⟩ := StalkRing.repr x hu
  rw [scalarAt_germ] at hx
  obtain ⟨V,hv,i,j,e⟩ := StalkRing.common hx
  exact ⟨V,j,hv,ρ A.R i r, (pull_res (projectionMap A).ringMap i r).symm.trans e⟩

theorem unitMap_mono (a : Atlas A) : Mono (unitMap A) := by
  constructor
  intro M r s e
  ext U x
  have k := congrArg (fun i => action i U.unop x) e
  apply A.ext
  intro p
  let w : above A U.unop := ⟨lift a p.val,lift_mem a p.property⟩
  have he (b : Coeff A.R U.unop) :
      imageVal w (pull (projectionMap A).ringMap U.unop b) = A.ev p b :=
    ((projectionMap A).ev b w).trans
      (congrArg (fun q : U.unop => A.ev q b) (Subtype.ext (base_lift a p.val)))
  exact (he _).symm.trans ((congrArg (imageVal w) k).trans (he _))
end Oka.Grauert.Normalize
