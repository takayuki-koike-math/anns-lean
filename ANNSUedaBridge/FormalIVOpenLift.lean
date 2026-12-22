module

public import ANNSUedaBridge.FormalIVToJets

/-! # ANNS IV.2.14. Lifting and multiplication on a cofinal system of open neighbourhoods -/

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

namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic JetStage

def NearOpen (K : Set R.space) (P : Opens R.space → Prop) : Prop :=
  ∀ (U : Opens R.space), K ⊆ (U : Set R.space) →
    ∃ V : Opens R.space, K ⊆ (V : Set R.space) ∧ V ≤ U ∧ P V

theorem rep_near {P : Opens R.space → Prop} (h : NearOpen K P) (s : Sec R K) :
    ∃ (U : Opens R.space) (i : K ⊆ (U : Set R.space)) (t : Ringed.Sections R.space U),
      P U ∧ ofOpen i t = s := by
  obtain ⟨V,j,a,rfl⟩ := rep s
  obtain ⟨W,k,l,hW⟩ := h V j
  exact ⟨W,k,_,hW,restrict_res k l a⟩

theorem toJets_onto (h : IsFormal R) (k : IsCompact K) (n : ℕ)
    (a : NearOpen K (fun V => Surjective ((thick (ideal R) n).restriction V))) :
    Surjective (toJets R K n) := by
  intro s
  let J := thick (ideal R) n
  obtain ⟨W,i,t,e⟩ := rep (Compact.traceEquiv h k n s)
  let U := Compact.upOpen R n W
  have j : K ⊆ (U : Set R.space) := fun y hy => @i (Compact.place R n y) hy
  obtain ⟨V,b,l,u⟩ := a U j
  have g : J.pre V ≤ W := fun _ hy => l hy
  obtain ⟨v,hv⟩ := u ((stage R n).space.presheaf.map (homOfLE g).op t)
  refine ⟨ofOpen b v,(Compact.traceEquiv h k n).injective ?_⟩
  have f : Compact.onStage R K n ⊆ {p : J.base | p ∈ J.pre V} :=
    fun _ hy => b hy
  exact (toJets_trace h k n b v).trans ((congrArg (ofOpen (R := stage R n)
    (U := J.pre V) f) hv).trans ((restrict_res f g t).trans e))

theorem idealOn_le (J : DefiningIdeal R) (K : Set R.space) (n : ℕ) :
    idealOn J K ^ n ≤ idealOn (powerIdeal J n) K := by
  apply le_iInf
  intro p
  rw [power_at,← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (iInf_le _ p)) _

theorem idealOn_power (J : DefiningIdeal R) (n : ℕ)
    (a : NearOpen K (fun V => (powerIdeal J n).onOpen V = J.onOpen V ^ n)) :
    idealOn (powerIdeal J n) K = idealOn J K ^ n := by
  refine le_antisymm ?_ (idealOn_le J K n)
  intro s hs
  obtain ⟨U,i,t,ht,rfl⟩ := ideal_rep _ hs
  obtain ⟨V,j,l,g⟩ := a U i
  have b : R.space.presheaf.map (homOfLE l).op t ∈ (powerIdeal J n).onOpen V := by
    apply ((powerIdeal J n).onOpen_iff _).mpr
    intro p
    rw [germAt_res]
    exact (powerIdeal J n).germ_mem (l p.property) ht
  rw [g] at b
  have f : (J.onOpen V).map (ofOpen (R := R) j) ≤ idealOn J K :=
    Ideal.map_le_iff_le_comap.mpr (fun _ hz => ofOpen_mem J j hz)
  have u : ((J.onOpen V) ^ n).map (ofOpen (R := R) j) ≤ idealOn J K ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono f n
  rw [← restrict_res j l t]
  exact u (Ideal.mem_map_of_mem _ b)

end Near

end ANNS.ChapterIV.SteinLimit
