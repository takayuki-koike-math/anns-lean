module

public import Oka.GeneralGrauert
public import Oka.ProperGrauert

/-! Unconditional bounds for higher direct images with nilpotents. For locally isolated support, one only needs the normal family argument on the reduction of the domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable {p : Y}


theorem ZeroOn.layer (T : Thickening R A) (h : ZeroOn M U) (k : ℕ) : ZeroOn (T.layer M k) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro V i s
    exact Subtype.ext (ih i s.val)

theorem ZeroOn.graded (T : Thickening R A) (h : ZeroOn M U) : ZeroOn (T.graded M) U := by
  intro V i s
  choose W j hw t ht using fun x : V => T.q_lift s x x.property
  apply local_eq _ j (fun x hx => ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  intro x
  rw [rst_zero,← ht,h ((j x).trans i) (t x),map_zero]

variable (u : Layers.Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (a : Atlas A) (b : Atlas B) (hf : IsProperMap f)

include a b hf in
theorem thick_vanishing (p : Y) :
    ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
      ∀ {L : SheafOfModules.{0} R}, Coherent R L → ∀ q : ℕ, m ≤ q →
        IsZero (Open.restrict V (((direct u.σ).rightDerived q).obj L)) := by
  obtain ⟨C⟩ := pairCover (f := f) a hf p
  refine ⟨C.base,max 1 C.s.card,C.mem,?_⟩
  intro L hL q hq
  cases q with
  | zero => omega
  | succ n =>
    apply ZeroOn.isZero
    apply derived_zeroOn
    intro W i y hy
    obtain ⟨V,j,hv,hs⟩ := b y W hy
    refine ⟨V,j,hv,cover_vanish _ C.small C.s ((pre_le f (j.trans i)).trans C.covers)
      ?_ (by omega)⟩
    intro t _ ht
    exact Layers.acyclic (T := T) hL (C.intersect_compact t ht)
      (fun _ hx => subset_closure hx.2) ((finite_stein _ C.smallStein t ht).graph g hs)

variable [LocallyCompactSpace Y] (sm : Montel.Smooth A) (hM : Coherent R M)

include sm a b hf hM in
theorem thick_isolated (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧
    ZeroOn M (pre f (V ⊓ ⟨{y}ᶜ,isClosed_singleton.isOpen_compl⟩)))
    (q : ℕ) : Coherent S (((direct u.σ).rightDerived q).obj M) := by
  apply Layers.of_graded u b hM a hf _ q
  intro k j
  apply proper_isolated g sm a b hf (T.graded_coherent (T.layer_coherent hM k)) _ j
  intro y
  obtain ⟨V,hv,h⟩ := h y
  exact ⟨V,hv,ZeroOn.graded T (ZeroOn.layer T h k)⟩

include sm a b hf hM in
theorem thick_discrete [DiscreteTopology Y] (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  Layers.of_graded u b hM a hf (fun k j => proper_discrete g sm a b hf
    (T.graded_coherent (T.layer_coherent hM k)) j) q

section
variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable {Z : Opens X} [CompactSpace Z] [SecondCountableTopology Z]
variable {F : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {L : SheafOfModules.{0} F} {E : Thickening F (manifold (Fin d → ℂ) Z)}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem compact_thick {S₀ : TopCat.Sheaf RingCat.{0} (TopCat.of Point)}
    {D₀ : Thickening S₀ (manifold (Fin 0 → ℂ) Point)}
    (v : Layers.Lift E D₀ (projection Z))
    (hL : Coherent F L) (q : ℕ) : Coherent _ (((direct v.σ).rightDerived q).obj L) := by
  have hp : IsProperMap (TopCat.ofHom (X := Z) (Y := Point)
      ⟨fun _ => ⟨0,trivial⟩,continuous_const⟩) := by
    exact isProperMap_iff_isCompact_preimage.mpr ⟨continuous_const,
      fun K hk => (hk.isClosed.preimage continuous_const).isCompact⟩
  exact Layers.of_graded v (manifold_atlas Point) hL (manifold_atlas (d := d) Z) hp
    (fun k j => compact_coherent (E.graded_coherent (E.layer_coherent hL k)) j) q

end

end Oka.Grauert
