module

public import ANNS.ChapterIII.SeparateSingular

/-! # ANNS III.2.71–72. Finite modification data with optional divisor conditions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}

/-- The target may be singular along the nonunit locus. -/
structure Base (I : DefiningIdeal R) : Prop where
  space : IsComplexSpace R
  reduced : Reduced R
  analytic : AnalyticSubset R I.support
  dense : Dense I.supportᶜ
  outside : SmoothOff R I.support

theorem Base.manifold (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) : Base I :=
  ⟨example_2_31_i h,Components.manifold_reduced h,analytic_support _ hi.1,
    hn.dense h hi.1,smooth_off h _⟩

theorem Base.singular (h : IsComplexSpace R) (hr : Reduced R) : Base (singularIdeal R) :=
  ⟨h,hr,by rw [singular_support h]; exact (theorem_2_52 h).2.1,
    by rw [singular_support h]; exact dense_outside h hr,
    by rw [singular_support h]; exact singular_smooth_off R⟩

theorem Base.pull (a : Base I) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Base (extendIdeal i I) := by
  refine ⟨space_out i a.space,ReducedFunctions.reduced_open i a.reduced,?_,?_,?_⟩
  · rw [extend_support]
    exact analytic_preimage a.analytic i
  · rw [extend_support,← preimage_compl]
    exact dense_open i a.dense
  rw [extend_support]
  intro y hy
  obtain ⟨d,hd⟩ := a.outside _ hy
  exact ⟨d,(ModeledAt.open_iff i).mp hd⟩

/-- Retain precisely the conclusions supplied on every piece. -/
def Solved (I : DefiningIdeal R) (n : ℕ) (snc inv : Prop) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support n ∧ IsComplexManifold T ∧
    (snc → Simple T (π.val.base ⁻¹' I.support)) ∧
    (inv → Modules.Invertible (extendIdeal π I).asModule)

theorem Solved.empty (a : Base I) (e : I.support = ∅) : Solved I 0 snc inv := by
  have h : IsComplexManifold R :=
    (manifold_iff_nonSingular a.space).mpr (fun x => a.outside x (by rw [e]; simp))
  refine ⟨R,𝟙 R,Steps.identity a.space a.reduced _,h,fun _ => ?_,fun _ => ?_⟩
  · rw [e,preimage_empty]
    exact simple_empty h
  have t : (extendIdeal (𝟙 R) I).support = ∅ := by rw [extend_support,e,preimage_empty]
  rw [unit_of_empty t]
  exact unit_invertible _

theorem Solved.log (a : Base I) (b : Solved I n True True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support n ∧ LogResolution I π := by
  obtain ⟨T,π,s,k,e,l⟩ := b
  exact ⟨T,π,s,resolve_of_steps a.analytic a.dense k s ⟨l trivial,e trivial⟩⟩

theorem Solved.of_log {φ : T ⟶ R} (a : LogResolution I φ) : ∃ n, Solved I n True True := by
  obtain ⟨n,t⟩ := a.steps
  exact ⟨n,_,φ,t,a.smooth,fun _ => a.principal.normal,fun _ => a.principal.invertible⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
