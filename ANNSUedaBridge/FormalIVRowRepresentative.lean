module

public import ANNSUedaBridge.FormalIVCartanOpen
public import ANNSUedaBridge.FormalIVRepresentatives
public import ANNSUedaBridge.FormalIVEquations

/-! # ANNS IV.2.14. Lifting a relation to a Stein neighbourhood -/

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

abbrev openCut (i : V ≤ U) : Ringed.Sections R.space U →+* Ringed.Sections R.space V :=
  (R.space.presheaf.map (homOfLE i).op).hom

theorem openCut_comp (i : W ≤ V) (j : V ≤ U) (s : Ringed.Sections R.space U) :
    openCut i (openCut j s) = openCut (i.trans j) s := by
  apply TopCat.Presheaf.section_ext R.space.sheaf W
  intro x hx
  exact (germAt_res i hx (openCut j s)).trans
    ((germAt_res j (i hx) s).trans (germAt_res (i.trans j) hx s).symm)

omit [Fintype I] in
theorem ofOpen_cut (i : K ⊆ (V : Set R.space)) (j : V ≤ U) (a : I → Ringed.Sections R.space U) :
    ofOpen i ∘ (openCut j ∘ a) = ofOpen (Set.Subset.trans i j) ∘ a :=
  funext fun t => restrict_res i j (a t)

namespace SteinAround
variable {h : IsComplexSpace R} (k : SteinAround h K)
include k

theorem stein_tuple (a : I → Sec R K) :
    ∃ (U : Opens R.space) (i : K ⊆ (U : Set R.space)),
      SteinOpen (ThickModel.functions h) U ∧
      ∃ f : I → Ringed.Sections R.space U, ofOpen i ∘ f = a := by
  obtain ⟨W,w,t,rfl⟩ := tuple a
  obtain ⟨U,i,j,b⟩ := k.basis W w
  exact ⟨U,i,b,_,ofOpen_cut i j t⟩

theorem equation {a : I → Ringed.Sections R.space U} {x : I → Sec R K}
    (i : K ⊆ (U : Set R.space)) (j : V ≤ U) (v : K ⊆ (V : Set R.space))
    (e : row (ofOpen i ∘ a) x = 0) :
    ∃ (W : Opens R.space) (l : W ≤ V) (w : K ⊆ (W : Set R.space)),
      SteinOpen (ThickModel.functions h) W ∧ ∃ t : I → Ringed.Sections R.space W,
        ofOpen w ∘ t = x ∧ row (openCut (l.trans j) ∘ a) t = 0 := by
  obtain ⟨P,p,d,b,rfl⟩ := tuple_on x v
  let f := openCut (d.trans j) ∘ a
  have z : ofOpen p (row f b) = ofOpen p 0 := by
    rw [row_natural,map_zero,ofOpen_cut]
    exact e
  obtain ⟨T,r,u,eq⟩ := shrink_eq p _ _ z
  obtain ⟨W,w,y,c⟩ := k.basis T u
  refine ⟨W,(y.trans r).trans d,w,c,openCut (y.trans r) ∘ b,ofOpen_cut w _ b,?_⟩
  have q : openCut (y.trans r) (row f b) = 0 := by
    rw [← openCut_comp y r,show openCut r (row f b) = openCut r 0 from eq,map_zero,map_zero]
  rw [row_natural] at q
  have g : openCut (y.trans r) ∘ f = openCut (((y.trans r).trans d).trans j) ∘ a :=
    funext fun l => openCut_comp _ _ (a l)
  rwa [g] at q

end SteinAround

end Near

end ANNS.ChapterIV.SteinLimit
