module

public import ANNSUedaBridge.FormalIVCompatibleFrame

/-! # ANNS IV.2.16. Simultaneous lifting in a finite frame -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Division

theorem Killed.smul_eq (v : Killed M n) {a b : Division.Fun R U}
    (e : (thick (ideal R) n).restriction U a = (thick (ideal R) n).restriction U b)
    (t : Coherence.Sec M U) : a • t = b • t := by
  apply (v.onto U).1
  rw [map_smul,map_smul]
  let D := thick (ideal R) n
  exact congrArg (fun c : Coherence.Coeff (ComplexGeometry.structureSheaf (stage R n)) (D.pre U) =>
    c • pulled D t) e

theorem Killed.linear_eq (v : Killed M n) {a b : I → Division.Fun R U}
    (e : ∀ i, (thick (ideal R) n).restriction U (a i) =
      (thick (ideal R) n).restriction U (b i))
    (s : I → Coherence.Sec M U) : linMap s a = linMap s b :=
  Finset.sum_congr rfl fun i _ => v.smul_eq (e i) (s i)

theorem frame_lift {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec M U} (g : Spans M s)
    {z : ∀ n, Coherence.Sec (level M n) U} (w : Compatible M U z) :
    ∃ f : I → Division.Fun R U, ∀ n, (projection M n).val.app (op U) (linMap s f) = z n := by
  obtain ⟨a,b,d⟩ := represent u k e g w
  choose f p using fun i => realize_coefficients h (fun n => a n i) (fun n => d n i)
  refine ⟨f,fun n => ?_⟩
  have v : Killed (level M n) n := level_killed h k.1 n
  rw [lin_project]
  exact (v.linear_eq (b := a n) (a := f) (fun i => p i n) _).trans (b n)

theorem frame_around (h : IsFormal R) (k : LocallyFinitelyGenerated M) (b : x ∈ U) :
    ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧ Compact.Simultaneous h V ∧
      Framed (ideal R) V ∧ ∃ (r : ℕ) (s : Fin r → Coherence.Sec M V), Spans M s := by
  obtain ⟨A,a,r,t,g⟩ := k x
  obtain ⟨B,d,e⟩ := frame_at (Compact.ideal_coherent h) x
  obtain ⟨V,i,u,q⟩ := Compact.simultaneous_basis h (U := U ⊓ (A ⊓ B)) (x := x) ⟨b,a,d⟩
  let j : V ≤ A ⊓ B := i.trans inf_le_right
  exact ⟨V,i.trans inf_le_left,u,q,e.cut (j.trans inf_le_right),r,_,
    cut_spans (j.trans inf_le_left) g⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
