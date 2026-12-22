module

public import ANNSUedaBridge.FormalIVRowOpen
public import ANNSUedaBridge.FormalIVRowFlat

/-! # ANNS IV.2.14. From Cartan's theorem for relations to flatness of analytic restriction -/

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

abbrev SheafRing (R : LocRingSpC) := ComplexGeometry.structureSheaf R

theorem row_eq (a : I → Ringed.Sections R.space U)
    (i : V ≤ U) (x : I → Ringed.Sections R.space V) :
    row (openCut i ∘ a) x =
      lin (M := SheafOfModules.unit (SheafRing R)) a i x := by
  rw [row_apply,lin]
  exact Finset.sum_congr rfl fun j _ => mul_comm (openCut i (a j)) (x j)

theorem row_id (a x : I → Ringed.Sections R.space U) :
    row a x = lin (M := SheafOfModules.unit (SheafRing R)) a le_rfl x := by
  simp only [lin,Oka.Transfer.rst_id]
  exact Finset.sum_congr rfl fun j _ => mul_comm (a j) (x j)

/-- The relations over U need only generate on one neighbourhood of K. -/
theorem solve_rows (h : IsComplexSpace R) (u : SteinOpen (ThickModel.functions h) U)
    (k : IsCompact K) (i : K ⊆ (U : Set R.space)) (a : I → Ringed.Sections R.space U) :
    SolvesNear h K a := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  have c := (coherentRing_iff_oka _).mp h.coherent
  obtain ⟨J,t,r,V,j,v,q,m⟩ := Relations.open_kernel
    (M := SheafOfModules.unit (SheafRing R)) (ThickModel.thickening h) u c c a k i
  refine ⟨V,j,v,?_⟩
  intro W l b x e
  rw [row_eq] at e
  obtain ⟨d,a'⟩ := m W l b x e
  exact Generated.of_matrix r d (fun t => (row_id a (r t)).trans (q t))
    (fun i => congrFun a' i)

theorem SteinAround.flat {h : IsComplexSpace R} (a : SteinAround h K)
    (b : SteinAround h L) (i : K ⊆ L) : (restrict i).Flat :=
  a.restrict_flat_of b i (fun u j => solve_rows h u a.compact j)

end Near

end ANNS.ChapterIV.SteinLimit
