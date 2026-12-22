module

public import ANNS.ChapterIII.CechGlobalLifts

/-! # ANNS III.2.161, (218). A countable shrinking with simultaneous global lifts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.CechLadder

open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.CechSign
open HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {X : TopCat.{0}} {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {K : CochainComplex (SheafOfModules.{0} R) ℕ}
    {i n j : ℕ}


open Set
theorem exists_shrinking [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (u : iSup U = ⊤) :
    ∃ (κ : Type) (_ : Countable κ) (V : κ → Opens X) (r : Refinement U V),
      iSup V = ⊤ ∧ Shrinks r := by
  choose i hi using fun x : X => Opens.mem_iSup.mp (show x ∈ iSup U by rw [u]; trivial)
  choose A ho h sub _ using fun x : X => exists_open_between_and_isCompact_closure
    isCompact_singleton (U (i x)).isOpen (singleton_subset_iff.mpr (hi x))
  let D : X → Opens X := fun x => ⟨A x, ho x⟩
  have mem : ∀ x, x ∈ D x := fun x => h x rfl
  obtain ⟨T,hT,e⟩ := isOpen_iUnion_countable (fun x => (D x : Set X)) (fun x => (D x).isOpen)
  let _ : Countable ↥T := hT.to_subtype
  have cov : iSup (fun t : T => D t.val) = ⊤ := by
    apply top_unique
    intro x _
    have k : x ∈ ⋃ t ∈ T, (D t : Set X) := by
      rw [e]
      exact Set.mem_iUnion.mpr ⟨x,mem x⟩
    obtain ⟨t,ht,h⟩ := Set.mem_iUnion₂.mp k
    exact Opens.mem_iSup.mpr ⟨⟨t,ht⟩,h⟩
  exact ⟨T,inferInstance,fun t => D t.val,
    ⟨fun t => i t.val,fun t => Set.Subset.trans subset_closure (sub t.val)⟩,
    cov,fun t => sub t.val⟩

open LocalDeRham FunctionRegularity
open scoped ContDiff Manifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

theorem lift_descent (D : Diagram E X) {N : SheafOfModules.{0} (Coeff X)}
    {a : N ⟶ D.K.X 0} (h : SheafModules.LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (u : iSup U = ⊤) (r : Refinement U V) (hr : Shrinks r)
    (z : CechSign.C N U (n+1)) (hz : d (ab N) U (n+1) z = 0) :
    ∃ (B : CechLadder.Global D.K κ) (s : (CechSign.Γ _).obj (D.K.cycles (n+1))),
      Eqs (localize V B) 0 n (push V a (n+1) (pull (ab N).obj r (n+1) z)) n
        (D.globalValue (n+1) s) := by
  obtain ⟨s,st⟩ := CechSign.exists_representative u (smooth_term_acyclic 𝓘(ℝ,E) X ⊤ h)
    (DolbeaultRows.rows_exact D u) z hz
  obtain ⟨B,he⟩ := shrink_steps r st
  obtain ⟨Y,e⟩ := simultaneous r (K := D.K) (fun i => (D.w i).soft) hr B
  exact ⟨Y,s,e.symm ▸ he⟩

end ANNS.ChapterIII.CechLadder
