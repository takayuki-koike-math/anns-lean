module

public import ANNS.ChapterIII.ToroidalExponential
public import ANNS.ChapterIII.KazamaBarrier
public import Oka.SteinCoherence
public import Oka.SteinDomains
public import ANNS.ChapterIII.FiberCechInjection

/-! # ANNS III.2.202. Cartan B in the two exponential coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open Oka.Stein Oka.AnalyticSheaf
open ANNS.ChapterII OrderedCech OrderedCech.Comparison FiberExpansion
attribute [local instance] OrderedCech.has_ext

def punctures : Opens E := ⟨Ω,sheet_open _⟩

theorem hull_bound {U : Opens E} {K : Set U} {D : Set ℂ} (k : IsCompact K)
    (h : AnalyticOnNhd ℂ f U) (d : MapsTo f U D) :
    let T := (f ∘ (Subtype.val : U → E)) '' (HolomorphicHull E U K)
    IsCompact (closure T) ∧ closure T ⊆ D := by
  have val (G : E → ℂ) (hg : AnalyticOnNhd ℂ G U) (r : ℝ)
      (b : ∀ v ∈ K, ‖G v.val‖ ≤ r) :
      ∀ v ∈ HolomorphicHull E U K, ‖G v.val‖ ≤ r :=
    fun _ hv => hv G (contMDiffOn_iff_contDiffOn.mpr
      (hg.contDiffOn U.isOpen.uniqueDiffOn)) r b
  refine bounded_coordinate (f ∘ Subtype.val)
    (h.continuousOn.comp_continuous continuous_subtypeVal (fun x => x.property))
    (fun v => d v.property) k (val f h) ?_
  intro z hz
  exact val (fun x => (f x-z)⁻¹) (fun x hx => ((h x hx).sub analyticAt_const).inv
    (sub_ne_zero.mpr fun e => hz ((show f x = z from e) ▸ d hx)))

theorem product_convex (U : Opens E) (P Q : Set ℂ) (e : (U : Set E) = P ×ˢ Q) :
    Oka.Stein.HolomorphicallyConvex E U := by
  intro K k
  have i (x : E) (hx : x ∈ U) : x.1 ∈ P ∧ x.2 ∈ Q := (show x ∈ P ×ˢ Q from e ▸ hx)
  obtain ⟨b,t⟩ := hull_bound (f:=Prod.fst) (D:=P) k (fun _ _ => analyticAt_fst)
    (fun x hx => (i x hx).1)
  obtain ⟨g,z⟩ := hull_bound (f:=Prod.snd) (D:=Q) k (fun _ _ => analyticAt_snd)
    (fun x hx => (i x hx).2)
  have l := Set.prod_mono t z
  rw [← e] at l
  have s : IsClosed (HolomorphicHull E U K) := by
    rw [← hull_eq]
    exact (manifold E U).hull_closed K
  have compact_in {T : Set E} (ht : IsCompact T) (hle : T ⊆ U) :
      IsCompact ((Subtype.val : U → E) ⁻¹' T) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hle)]
  exact (compact_in (b.prod g) l).of_isClosed_subset s
    (fun x hx => ⟨subset_closure ⟨x,hx,rfl⟩,subset_closure ⟨x,hx,rfl⟩⟩)

theorem punctures_convex : Oka.Stein.HolomorphicallyConvex E punctures :=
  product_convex _ {0}ᶜ {0}ᶜ rfl

abbrev ring (U : Opens E) := structureSheaf (E:=E) U
abbrev scalar (U : Opens E) := SheafOfModules.unit (ring U)
abbrev holo (U : Opens E) := CechOne.ab (X:=TopCat.of U) (scalar U)

theorem vanish {U : Opens E} (h : Oka.Stein.HolomorphicallyConvex E U) {q : ℕ} (hq : 0 < q) :
    Subsingleton ((holo U).H q) := by
  let _ := U.isOpen.isLocallyClosed.locallyCompactSpace
  exact (domain_stein h).structure_vanish hq

end ANNS.ChapterIII.Kazama.Toroidal
