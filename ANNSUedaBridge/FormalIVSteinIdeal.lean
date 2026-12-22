module

public import ANNSUedaBridge.FormalIVCartanOpen

/-! # ANNS IV.2.14. Finiteness and powers of the ideal on a compact set with Stein neighbourhoods -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Oka.Grauert Oka.Stein
open Oka.Transfer (rst rst_rst)
namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (ComplexGeometry.structureSheaf R)} {I : Type} [Fintype I]

open Intrinsic JetStage FormalSpace.OpenTower
variable {h : IsComplexSpace R} {J : DefiningIdeal R}
namespace SteinAround
variable (a : SteinAround h K)
include a

theorem ideal_generators (m : J.IsCoherent) (i : K ⊆ (U : Set R.space)) :
    ∃ (V : Opens R.space) (_ : V ≤ U) (_ : K ⊆ (V : Set R.space)),
      SteinOpen (ThickModel.functions h) V ∧ ∃ (r : ℕ) (s : Fin r → Ringed.Sections R.space V),
        ∀ y (hy : y ∈ V), J.atPoint y = generatedAt (R := R) s hy := by
  obtain ⟨V,j,v,q,r,t,g⟩ := a.generators (M := J.asModule) m i
  exact ⟨V,j,v,q,r,fun l => (t l).val,fun _ hy => J.atPoint_span t g hy⟩

theorem powers (m : J.IsCoherent) (n : ℕ) :
    NearOpen K (fun V => (powerIdeal J n).onOpen V = J.onOpen V ^ n) := by
  intro U i
  obtain ⟨V,j,v,q,_,s,g⟩ := a.ideal_generators m i
  exact ⟨V,v,j,power_sections h q m s g n⟩

theorem ideal_power (m : J.IsCoherent) (n : ℕ) :
    idealOn (powerIdeal J n) K = idealOn J K ^ n :=
  idealOn_power J n (a.powers m n)

theorem lift (m : J.IsCoherent) (n : ℕ) :
    NearOpen K (fun V => Surjective ((thick J n).restriction V)) := by
  intro U i
  obtain ⟨V,v,j,t⟩ := a.basis U i
  exact ⟨V,v,j,lift_thick h t m n⟩

theorem jets_onto (n : ℕ) : Surjective (toJets R K n) :=
  toJets_onto (example_2_9 h) a.compact n (a.lift (Intrinsic.coherent h) n)

theorem span_near (m : J.IsCoherent) {r : ℕ} (s : Fin r → Ringed.Sections R.space U)
    (i : K ⊆ (U : Set R.space))
    (g : ∀ y (hy : y ∈ U), J.atPoint y = generatedAt (R := R) s hy) :
    idealOn J K = Ideal.span (range (ofOpen i ∘ s)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro x hx
    obtain ⟨W,w,t,ht,rfl⟩ := ideal_rep J hx
    obtain ⟨V,v,j,b⟩ := a.basis (U ⊓ W) (fun _ hy => ⟨i hy,w hy⟩)
    let l : V ≤ U := j.trans inf_le_left
    let d : V ≤ W := j.trans inf_le_right
    let f (l' : Fin r) := R.space.presheaf.map (homOfLE l).op (s l')
    have fg (y) (hy : y ∈ V) : J.atPoint y = generatedAt (R := R) f hy := by
      rw [g y (l hy)]
      unfold generatedAt f
      simp only [germAt_res]
    have m' : R.space.presheaf.map (homOfLE d).op t ∈ J.onOpen V := by
      apply (J.onOpen_iff _).mpr
      intro p
      rw [germAt_res]
      exact J.germ_mem (d p.property) ht
    have y := Ideal.mem_map_of_mem (ofOpen (R := R) v) m'
    have u : ofOpen v ∘ f = ofOpen i ∘ s := funext fun b => restrict_res v l (s b)
    rwa [span_sections h b m f fg,Ideal.map_span,← range_comp,u,restrict_res] at y
  · rintro _ ⟨j,rfl⟩
    exact (mem_ideal J).mpr fun y hy =>
      (g y (i hy)).ge (Ideal.subset_span (mem_range_self j))

theorem ideal_finite (m : J.IsCoherent) : (idealOn J K).FG := by
  obtain ⟨V,_,v,_,r,s,g⟩ := a.ideal_generators (U := ⊤) m (fun _ _ => trivial)
  rw [a.span_near m s v g]
  exact Submodule.fg_span (finite_range _)

end SteinAround

end Near

end ANNS.ChapterIV.SteinLimit
