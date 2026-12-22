module

public import ANNSUedaBridge.FormalIVDirectFrame
public import ANNSUedaBridge.FormalIVLiftLinear

/-! # ANNS IV.2.16. Presentations lifted to the formal ring on a simultaneous Stein open -/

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

abbrev extension (R : LocRingSpC) (n : ℕ) (E : Sh (stage R n)) : Sh R :=
  push (thick (ideal R) n) E

theorem extend_relations {h : IsFormal R} (u : Compact.Simultaneous h U)
    (e : Framed (ideal R) U) (n : ℕ) (E : Sh (stage R n))
    (s : I → Coherence.Sec E ((thick (ideal R) n).pre U))
    (r : J → I → Division.Fun (stage R n) ((thick (ideal R) n).pre U))
    (p : Presents (R := stage R n) (M := E) (B := (thick (ideal R) n).pre U) s r) :
    ∃ (K : Type) (_ : Fintype K) (w : K → I → Division.Fun R U),
      Presents (pushed (thick (ideal R) n) E U s) w := by
  let D := thick (ideal R) n
  choose v b using fun j i => scalar_onto u n (r j i)
  have k : pullCols D v = r := funext fun j => funext (b j)
  rw [← k] at p
  obtain ⟨L,t,z,q,_⟩ := e.free I n
  refine ⟨J ⊕ L,inferInstance,Sum.elim v z,?_⟩
  intro y a
  rw [cols_sum,span_sum,← q y a]
  have d := direct_ker D E (Compact.place R n y) (U := U) a s v p
  have l : D.atPoint y = (ideal R).atPoint y ^ (n+1) := power_at (ideal R) (n+1) y
  change LinearMap.ker (equation (x := y) (B := U) a (pushed D E U s)) =
      Submodule.span (LocalRing R y) (Set.range (cols a v)) ⊔
      D.atPoint y • (⊤ : Submodule (LocalRing R y) (I → LocalRing R y)) at d
  rw [l] at d
  exact d

theorem extend_presentation (h : IsFormal R) (n : ℕ) (E : Sh (stage R n))
    (k : LocallyPresented E) : LocallyPresented (extension R n E) := by
  intro x
  let D := thick (ideal R) n
  obtain ⟨A,b,I,J,i,j,s,r,g,e⟩ := k (Compact.place R n x)
  obtain ⟨B,d,t⟩ := frame_at (Compact.ideal_coherent h) x
  obtain ⟨U,l,v,u⟩ := Compact.simultaneous_basis h (U := Compact.upOpen R n A ⊓ B)
    (x := x) ⟨b,d⟩
  let m : D.pre U ≤ A := fun _ a => (l a).1
  obtain ⟨K,w,z,o⟩ := extend_relations u (t.cut (l.trans inf_le_right)) n E
    (cutRow m s) (cutCols m r) (e.cut m)
  exact ⟨U,v,I,K,i,w,_,z,
    direct_spans D E (U := U) (support_stage R n) _ (cut_spans m g),o⟩

theorem extension_coherent (h : IsFormal R) (n : ℕ) (E : Sh (stage R n))
    (k : Coherent E) : Coherent (extension R n E) :=
  (extend_presentation h n E (presentation k)).coherent (proposition_2_15 h).1

end FormalModules

end ANNS.ChapterIV.SteinLimit
