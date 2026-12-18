module

public import Oka.SubspaceAtlas
public import Oka.SubspacePresentation

/-! Locally analytic subsets are locally closed. Over any such subset, reduced restriction preserves coherence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

theorem locally_closed (h : LocallyAnalytic B E) : IsLocallyClosed E := by
  let O := {x | ∀ᶠ y in 𝓝 x, y ∈ closure E → y ∈ E}
  have ho : IsOpen O := isOpen_setOfPred_eventually_nhds
  have he : E = O ∩ closure E := by
    ext x
    refine ⟨fun hx => ⟨?_,subset_closure hx⟩,fun hx => hx.1.self_of_nhds hx.2⟩
    obtain ⟨V,hv,I,_,s,e⟩ := h x hx
    have z := (equations_in_open s e le_rfl).closed
    let W : Opens V := ⟨_,z.isOpen_compl⟩
    change ∀ᶠ y in 𝓝 x, _
    filter_upwards [V.isOpen.mem_nhds hv] with y hy k
    by_contra l
    have m : y ∈ Open.up V W := (Open.up_mem V ⟨y,hy⟩).mpr l
    obtain ⟨w,⟨t,ht,rfl⟩,hw⟩ := mem_closure_iff_nhds.mp k _
      ((Open.up V W).isOpen.mem_nhds m)
    exact ht hw
  exact he.symm ▸ ho.isLocallyClosed.inter isClosed_closure.isLocallyClosed

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem coherent (h : LocallyAnalytic B E) (k : Coherent S M) :
    Coherent (B.induced E).R (sheaf D c M E) := by
  let _ := (locally_closed h).locallyCompactSpace
  exact coherent_of_ring D c E k (atlas b h).coherent

theorem pullback_coherent (h : LocallyAnalytic B E) (k : Coherent S M) :
    Coherent (B.induced E).R ((pullback D c E).obj M) :=
  coherent D c b h k
end Oka.Grauert.Restriction
