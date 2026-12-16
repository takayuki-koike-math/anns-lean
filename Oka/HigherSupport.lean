module

public import Oka.RemmertSupport
public import Oka.SupportReduction

/-! Analytic support and uniform vanishing of higher direct images over the compact image of the support. -/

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



theorem higher_support (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f N) (hN : Coherent R N) (q : ℕ) :
    AnalyticSubset B (moduleSupport (((direct u.σ).rightDerived q).obj N)) ∧
    moduleSupport (((direct u.σ).rightDerived q).obj N) ⊆ f '' moduleSupport N ∧
    AnalyticSubset B (f '' moduleSupport N) :=
  ⟨support_analytic_thickening D b (grauert_on_support u a b h hN q),support_direct u.σ h q,
    remmert_on_subset g a b (support_analytic_thickening T a hN) h⟩

theorem nonzero_stalk_locus (v : Map A B f) (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (hM : Coherent A.R M) (q : ℕ) :
    AnalyticSubset B {y | Nontrivial (AtPoint.G (((direct v.ringMap).rightDerived q).obj M) y)} := by
  have hm := proper_on_support v a b h hM q
  convert support_analytic b hm using 1
  ext y
  exact (AtPoint.support_iff hm.1).symm

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem vanishing_on_compact_image (u : Layers.Lift T D g) (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f N) (hc : IsCompact (f '' moduleSupport N)) :
    ∃ m : ℕ, ∀ q ≥ m, ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ moduleSupport N →
      Coherent R L → IsZero (((direct u.σ).rightDerived q).obj L) := by
  choose V m hv hz using grauert_support_vanishing u a b h
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun p => (V p : Set Y)) (fun p => (V p).isOpen)
    (fun p _ => mem_iUnion.mpr ⟨p,hv p⟩)
  refine ⟨s.sup m,?_⟩
  intro q hq L hl hL
  apply ZeroOn.global
  intro y
  by_cases hy : y ∈ f '' moduleSupport N
  · obtain ⟨p,hp,hy⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨V p,hy,hz p hl hL q ((Finset.le_sup hp).trans hq)⟩
  · let Z : Opens Y := ⟨(f '' moduleSupport N)ᶜ,h.closed_image.isOpen_compl⟩
    have he : pre f Z ≤ offSupport L :=
      fun x hx hx' => hx ⟨x,hl hx',rfl⟩
    exact ⟨Z,hy,zero_on_direct u.σ (zeroOn_iff.mpr he) q⟩

end Oka.Grauert
