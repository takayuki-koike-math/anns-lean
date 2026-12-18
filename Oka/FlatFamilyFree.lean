module

public import Oka.ClassFreeStalk

/-! Cohomology and base change in adjacent degrees without regularity of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {J K : Type}
include a b hf hM hr

theorem locally_free_iff (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (e : Function.Surjective (beta u M c a b q p)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M q) p n) ↔
      ∀ i, q = i+1 → Function.Surjective (beta u M c a b i p) := by
  let _ := StalkRing.ring D p
  obtain ⟨C,hC⟩ := hf.cover a p
  have w : GoodCover R B f C.small C.s.toList := cover_leray C T g
  obtain ⟨V,i,hv,I,J,K,fI,fJ,fK,v,t,s⟩ :=
    (w.models u a b hf hM (cover_chart C hC)).matrices D c hr (bounded u) C.mem q
  have ht := flat_terms u c d b hf hM k C.smallStein C.s.toList
  have o := (fibre_lift u c a b hM ht C.smallStein (cover_chart C hC) C.mem q
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) (s ⟨p,hv⟩)).mp e
  rw [← LocalRank.free_iff D c _ p (grauert_on_support u a b hf hM q),
    w.free_at_iff u p c b hM (cover_chart C hC) C.mem q (s ⟨p,hv⟩) o]
  cases q with
  | zero =>
    exact iff_of_true (first_matrix ht (initial_zero u M C.small C.s.toList c p)
      _ (s ⟨p,hv⟩)) (by intro i hi; omega)
  | succ j =>
    have r := fibre_previous u c a b hM ht C.smallStein (cover_chart C hC) C.mem j
      (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) (s ⟨p,hv⟩)
    refine ⟨?_,fun t => r.mp (t j rfl)⟩
    rintro l i eq
    exact Nat.succ.inj eq ▸ r.mpr l
end Oka.Grauert.FlatFamily
