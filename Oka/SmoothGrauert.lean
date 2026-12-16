module

public import Oka.FrameGrauert
public import Oka.CutCoherent

/-! The proper direct image theorem for arbitrary coherent sheaves on smooth spaces of bounded embedding dimension, including the manifold specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)



variable {d : ℕ}

namespace Poly
include a hf hM in
theorem stein_smooth (H : IsStein B)
    (sm : Smooth A) (dim : EmbeddingDimensionLE A d) (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply reflect H
  intro P
  let _ := (pre f P.outer).isOpen.locallyCompactSpace
  have h' : IsProperMap (Locality.part f P.outer ≫ P.map) :=
    (proper P).comp (Locality.sub_proper hf P.outer)
  apply coherent_via_iso (push_iso g P H M q)
  let a' := Locality.sub_atlas a (pre f P.outer)
  have c := Open.coherent (pre f P.outer) hM
  have sm' := Locality.sub_smooth sm (pre f P.outer)
  have dim' := Cut.sub_dimension dim (pre f P.outer)
  obtain ⟨T⟩ := Cut.coherent_topologies a' c sm'
  let _ := P.D.isOpen.locallyCompactSpace
  exact proper_charts (composite g P H) a' h' c sm' T (Poly.atlas _)
    (Cut.polydiscBase _) (Cut.localCuts _) dim' q

end Poly

include a b hf hM in
theorem proper_smooth (sm : Smooth A) (dim : EmbeddingDimensionLE A d) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro p D hp
  obtain ⟨U,i,hu,hs⟩ := b p D hp
  let _ := U.isOpen.locallyCompactSpace
  let _ := (pre f U).isOpen.locallyCompactSpace
  refine ⟨U,i,hu,coherent_via_iso (Locality.open_base_change g.ringMap U M q) ?_⟩
  exact Poly.stein_smooth (Locality.sub_map g U) (Locality.sub_atlas a _)
    (Locality.sub_proper hf U) (Open.coherent _ hM) hs (Locality.sub_smooth sm _) (Cut.sub_dimension dim _) q

section
variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable {D : Opens X} {u : TopCat.of D ⟶ TopCat.of Y}


omit [LocallyCompactSpace X] in
theorem manifold_coherent (v : Map (manifold (Fin d → ℂ) D) B u)
    (b : Atlas B) (hu : IsProperMap u)
    {N : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}
    (hN : Coherent _ N) (q : ℕ) :
    Coherent B.R (((direct v.ringMap).rightDerived q).obj N) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_smooth v (manifold_atlas D) b hu hN (Montel.smooth D) (manifold_dimension D) q

end

end Oka.Grauert
