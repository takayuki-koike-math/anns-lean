module

public import ANNSUedaBridge.JetCohomologyAmbient

/-! # ANNS IV.2.28. Applying compact-support finiteness to the actual analytic quotients -/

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
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


variable {J : DefiningIdeal R}

theorem support (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) (n : ℕ) :
    Oka.Grauert.moduleSupport (Powers.quotient J M n) ⊆ J.support := by
  intro x hx
  by_contra b
  let U : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
  apply hx
  refine ⟨U,b,?_⟩
  intro V i s
  apply sec_ext (M:=Powers.quotient J M n) (B:=V)
  intro y v
  exact (off_zero h hj hm n (i v) _).trans (off_zero h hj hm n (i v) _).symm

theorem compact_support (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (n : ℕ) :
    IsCompact (Oka.Grauert.moduleSupport (Powers.quotient J M n)) :=
  k.of_isClosed_subset (Oka.Grauert.support_closed _) (support h hj hm n)

theorem epi_stage (J : DefiningIdeal R) (M : Sh R) (n : ℕ) :
    Epi (Sequence.down (Powers.stages J M) (Nat.le_succ n)) :=
  epi_of_epi_fac (Powers.proj_down J M (Nat.le_succ n))

theorem ambient_jets (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (q : ℕ) :
    IsIso (limit.post (underlying (Powers.stages J M)) (groups R.space.toTopCat q)) :=
  ambient _ h (fun i => Powers.quotient_coherent h hj hm i.unop) (epi_stage J M)
    (fun i => compact_support h hj hm k i.unop) q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
