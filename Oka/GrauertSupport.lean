module

public import Oka.SupportCriterion
public import Oka.GrauertTheorem

/-! The higher direct images of a coherent module when the map is proper only on its closed support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} A.R} {N : SheafOfModules.{0} R}
open Cartan Montel
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]



namespace Poly

theorem supported_disc {I : Type} [Fintype I] (r : I → ℝ)
    {u : TopCat.of X ⟶ TopCat.of (polydisc (0 : I → ℂ) r)}
    (v : Map A (manifold (I → ℂ) (polydisc (0 : I → ℂ) r)) u)
    (a : Atlas A) (hf : ProperSupport u M) (hM : Coherent A.R M) (q : ℕ) :
    Coherent _ (imageModule v q M) := by
  let _ := (polydisc (0 : I → ℂ) r).isOpen.locallyCompactSpace
  exact Cut.Supported.of_base v a (atlas _) hf hM (Cut.localCuts _) (Cut.polydiscBase _) q

theorem supported_stein (g : Map A B f) (a : Atlas A) (hf : ProperSupport f M)
    (hM : Coherent A.R M) (H : IsStein B) (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply reflect H
  intro P
  let _ := (pre f P.outer).isOpen.locallyCompactSpace
  have h' := (hf.restrict P.outer).comp (j := P.map) (proper P)
  apply coherent_via_iso (push_iso g P H M q)
  exact supported_disc P.R (composite g P H) (Locality.sub_atlas a _) h' (Open.coherent _ hM) q

end Poly

/-- Grauert for reduced spaces with properness imposed only on the closed
support of the module. The original map can have noncompact fibres. -/
theorem proper_on_support (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent A.R M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro y D hy
  obtain ⟨U,i,hu,hs⟩ := b y D hy
  let _ := U.isOpen.locallyCompactSpace
  let _ := (pre f U).isOpen.locallyCompactSpace
  refine ⟨U,i,hu,coherent_via_iso (Locality.open_base_change g.ringMap U M q) ?_⟩
  exact Poly.supported_stein (Locality.sub_map g U) (Locality.sub_atlas a _)
    (hf.restrict U) (Open.coherent _ hM) hs q

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem supported_vanishing (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent A.R M) (p : Y) :
    ∃ (U : Opens Y) (m : ℕ), p ∈ U ∧ ∀ q ≥ m,
      ZeroOn (((direct g.ringMap).rightDerived q).obj M) U := by
  obtain ⟨C,hC⟩ := hf.cover a p
  refine ⟨C.base,max 1 C.s.card,C.mem,?_⟩
  intro q hq
  cases q with
  | zero => omega
  | succ n =>
    apply derived_zeroOn
    intro W i y hy
    obtain ⟨V,j,hv,h⟩ := b y W hy
    exact ⟨V,j,hv,C.exact g hM h hC (j.trans i) _ (by omega)⟩

end Oka.Grauert
