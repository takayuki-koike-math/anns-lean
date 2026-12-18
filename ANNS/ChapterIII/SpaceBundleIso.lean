module

public import ANNS.ChapterIII.SpaceBundleChange

/-! # ANNS III.2.58. Fibrewise holomorphic isomorphisms and isomorphisms of module sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Object
variable {P Q : Object X r} {ι : Type}

/-- A homeomorphism over X given locally by invertible holomorphic matrices.
No comparison of sheaves is part of the definition. -/
def Isomorphic (h : IsComplexSpace X) (P Q : Object X r) : Prop :=
  ∃ f : P.Total ≃ₜ Q.Total, (∀ z, Q.proj (f z) = P.proj z) ∧
    ∃ (ι : Type) (u : Local P Q ι), P.charts.ActsBy Q.charts f (u.change h)

def localOfChange (d : P.A.Change Q.A ι) : Local P Q ι :=
  ⟨d.W,d.cover,d.l,d.rgt,d.left,d.right,d.ψ⟩

theorem isomorphic_iff (h : IsComplexSpace X) (hr : Reduced X) :
    P.Isomorphic h Q ↔ Nonempty (P.A.Gauge Q.A) := by
  constructor
  · rintro ⟨f,_,ι,u,hu⟩
    have c := (u.compatible h hr).mp (P.charts.compatible_of_actsBy Q.charts hu)
    let d : P.A.Change Q.A ι :=
      ⟨u.W,u.cover,u.l,u.k,u.left,u.right,u.ψ,fun i j {_} ↦ c i j _⟩
    exact ⟨d.direct⟩
  · rintro ⟨g⟩
    let u : Local P Q (P.A.I × Q.A.I) := localOfChange g.change
    have c := (u.compatible h hr).mpr fun i j _ ↦ g.change.compatible i j
    exact ⟨P.charts.ofChange Q.charts (u.change h) c,
      P.charts.ofChange_over Q.charts (u.change h) c,_,u,
      P.charts.actsBy_ofChange Q.charts (u.change h) c⟩

/-- O_X(E), presented by its local coefficient vectors. -/
abbrev sections (P : Object X r) := P.A.moduleSheaf

theorem iso_sections (h : IsComplexSpace X) (hr : Reduced X) :
    P.Isomorphic h Q ↔ Nonempty (P.sections ≅ Q.sections) :=
  (isomorphic_iff h hr).trans (P.A.iso_iff Q.A).symm

theorem rank (P : Object X r) : Modules.Rank P.sections r := P.A.rank

theorem from_rank (h : IsComplexSpace X)
    {M : Modules.Mod X.space.toRingedSpace} (hr : Modules.Rank M r) :
    Nonempty ((ofData h (Frames.ofRank hr).transition).sections ≅ M) :=
  ⟨(Frames.ofRank hr).recovery.symm⟩

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
