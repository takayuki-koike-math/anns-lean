module

public import Oka.RestrictionFrame

/-! The reduced restriction is locally free wherever the generator number is locally constant relative to the subset. -/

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

variable (M)
theorem trivial_on {r : ℕ} (t : AlongFrame D c E M U r) :
    ImageRank.TrivialOn (sheaf D c M E) (cut E U) r := by
  obtain ⟨I,fi,k,s,h,t⟩ := t
  exact ⟨I,fi,k,free_iso D c s h t⟩

variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
include hc
theorem free (h : M.IsFiniteType) (p : E) (r : ℕ)
    (d : ∀ᶠ y in 𝓝 p.val, y ∈ E → size D c M y = r) :
    FreeNear (sheaf D c M E) p r := by
  obtain ⟨V,hv,s,hs⟩ := LocalRank.minimal D c M p.val b hc h
  obtain ⟨L,e,o,i⟩ := mem_nhds_iff.mp d
  let W := V ⊓ (⟨L,o⟩ : Opens Y)
  have k : W ≤ V := inf_le_left
  have l : Fintype.card (Fin (size D c M p.val)) = r :=
    (Fintype.card_fin _).trans (e i p.property)
  exact ⟨cut E W,⟨hv,i⟩,trivial_on D c M (along_frame D b c _
    hc (Thickening.Generates.cut hs k) l (fun y hy z => e hy.2 z))⟩
end Oka.Grauert.Restriction
