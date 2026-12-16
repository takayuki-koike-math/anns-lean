module

public import Oka.SupportLayers
public import Oka.GrauertManifold

/-! Properness on the support suffices in every degree, with singularities and nilpotents. A local upper bound is uniform in modules with smaller support. -/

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
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]



/-- Grauert with proper support, including nonreduced spaces. -/
theorem grauert_on_support (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f N) (hN : Coherent R N) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj N) := by
  apply coherent_of_basis
  intro y V hv
  obtain ⟨C,hc⟩ := h.cover a y
  refine ⟨C.base ⊓ V,inf_le_right,⟨C.mem,hv⟩,
    Layers.Supported.onCover C u b hN hc inf_le_left ?_ q⟩
  intro k j
  have e := support_le (ZeroOn.graded T (ZeroOn.layer T (zero_off N) k))
  exact proper_on_support g a b (h.mono e) (T.graded_coherent (T.layer_coherent hN k)) j

theorem grauert_local_support (u : Layers.Lift T D g)
    (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    (h : ProperSupport f N) (hN : Coherent R N) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj N) :=
  grauert_on_support u a.atlas b.atlas h hN q

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem grauert_support_vanishing (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f N) (p : Y) :
    ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport N → Coherent R L → ∀ q ≥ m,
        ZeroOn (((direct u.σ).rightDerived q).obj L) V := by
  obtain ⟨C,hC⟩ := h.cover a p
  refine ⟨C.base,max 1 C.s.card,C.mem,?_⟩
  intro L hl hL q hq
  cases q with
  | zero => omega
  | succ n =>
    apply derived_zeroOn
    intro W i y hy
    obtain ⟨V,j,hv,hs⟩ := b y W hy
    have hc := Carries.mono (C.covers_of_le hC hl) (pre_le f (j.trans i)) (le_refl _)
    refine ⟨V,j,hv,hc.restrict.exact _ inf_le_left
      (exact_cover _ C.small C.s ?_ (by omega))⟩
    intro t _ ht
    exact Layers.acyclic (T := T) hL (C.intersect_compact t ht)
      (fun _ hx => subset_closure hx.2) ((finite_stein _ C.smallStein t ht).graph g hs)

end Oka.Grauert
