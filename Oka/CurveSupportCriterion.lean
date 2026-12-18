module

public import Oka.CurveBounds

/-! A pointwise support and torsion criterion for the nonvanishing of fibre cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem off_of_empty_frame {N : SheafOfModules.{0} B.R}
    (ha : FreeNear N p 0) : p ∉ moduleSupport N := by
  obtain ⟨V,hv,I,fi,s,he,hs⟩ := ha
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp he
  intro h
  apply h
  refine ⟨V,hv,?_⟩
  intro W i t
  choose Z j hz a heq using fun x : W => spans_of_generates hs.1 x.val i x.property t
  apply local_eq N j (fun y hy => ⟨⟨y,hy⟩,hz _⟩)
  intro x
  rw [rst_zero,← heq]
  simp [PowerBound.combine]

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem size_zero_iff {N : SheafOfModules.{0} B.R} (hn : N.IsFiniteType) (p : Y) :
    size c N p = 0 ↔ p ∉ moduleSupport N := by
  constructor
  · intro he
    obtain ⟨V,hv,hV⟩ := upper c hn p
    exact off_of_empty_frame ((free_iff c hn p 0).mpr
      ⟨V,hv,fun y hy => Nat.eq_zero_of_le_zero ((hV y hy).trans_eq he)⟩)
  exact fun h => (size_zero c (zero_off N) h).1

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem isZero_of_size {N : SheafOfModules.{0} B.R} (hn : N.IsFiniteType)
    (hz : ∀ p, size c N p = 0) : IsZero N := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext U x
  exact zero_off N (show U.unop ≤ offSupport N from
    fun y _ => (size_zero_iff c hn y).mp (hz y)) x

include a hf hM h

theorem vanishing (hz : ∀ p, numbers c u M q p = 0) : IsZero (Parameter.image u M q) :=
  isZero_of_size c (coherent c u M q a hf hM).1 fun y =>
    Nat.eq_zero_of_le_zero ((size_le_numbers c u M q a h hf hM y).trans_eq (hz y))

theorem support_or_torsion (p : Y) :
    numbers c u M q p ≠ 0 ↔
      p ∈ moduleSupport (Parameter.image u M q) ∨ ¬ BijectiveAt c u M q a p := by
  have hi := size_zero_iff c (coherent c u M q a hf hM).1 p
  rw [numbers_eq c u M q a h hf hM,Ne,Nat.add_eq_zero_iff,hi,← excess_iff c u M q a h hf hM]
  unfold excess
  tauto

end Oka.Grauert.Curve
