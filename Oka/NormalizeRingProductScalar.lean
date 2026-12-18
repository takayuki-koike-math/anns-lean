module

public import Oka.NormalizeRingProduct
public import Oka.TraceTensorAction

/-! Components of the direct-image structure map are precisely the pointwise stalk maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U D : Opens X} {j : TopCat.of Y ⟶ TopCat.of X} {p : X}

variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (σ : S ⟶ directRing j R) (p : X) (x : Fiber j p)

abbrev toDirect : stalk S p →+* stalk (directRing j R) p :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of X) p).map σ.hom).hom

theorem toDirect_germ (h : p ∈ U) (s : Coeff S U) :
    toDirect (j := j) (R := R) σ p (germ S h s) =
      germ (directRing j R) h (pull (f := j) (R := R) σ U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h σ.hom s

theorem directProduct_scalar [T2Space Y] (t : FiniteOver j) (b : stalk S p) :
    directProduct t R p (toDirect (j := j) (R := R) σ p b) x =
      TraceTensor.alongHom (f := j) (R := R) σ p x b := by
  obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr b (show p ∈ (⊤ : Opens X) from trivial)
  rw [toDirect_germ,directProduct_germ,TraceTensor.along_germ]
  rfl
end Oka.Grauert.Normalize
