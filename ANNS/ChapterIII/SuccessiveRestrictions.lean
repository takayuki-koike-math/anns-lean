module

public import ANNS.ChapterIII.TransitiveBranches

/-! # ANNS III.2.59. Restriction of Weil divisors along identities and composites -/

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

open LocalCoordinates

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

scoped instance idOpen (R : LocRingSpC) :
    LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝟙 R.space))

scoped instance compOpen {S : LocRingSpC} (j : T ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion j.val] :
    LocallyRingedSpace.IsOpenImmersion (i ≫ j).val :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (i.val ≫ j.val))

theorem over_identity (P : Component R) : Over (𝟙 R) P P :=
  ⟨⟨P.property.1,P.property.2.1,Subset.rfl⟩,fun _ hb _ ↦ hb.2.2⟩

theorem restrict_identity (h : IsComplexSpace R) (L : Divisor R) :
    restrict (𝟙 R) h L = L :=
  ext fun P ↦ restrict_eq _ h h L (over_identity P)

variable {S : LocRingSpC} (j : T ⟶ S) [LocallyRingedSpace.IsOpenImmersion j.val]

theorem restrict_comp (h : IsComplexSpace R) (k : IsComplexSpace T)
    (l : IsComplexSpace S) (hd : ConstantDim S) (L : Divisor S) :
    restrict (i ≫ j) h L = restrict i h (restrict j k L) := by
  apply ext
  intro Q
  by_cases e : ∃ M : Component T, Over i Q M
  · obtain ⟨M,hm⟩ := e
    rw [restrict_eq i h k _ hm]
    by_cases f : ∃ P : Component S, Over j M P
    · obtain ⟨P,hp⟩ := f
      rw [restrict_eq j k l _ hp,restrict_eq _ h l _
        ((over_comp i j h k hd Q P).mpr ⟨M,hm,hp⟩)]
    have none : ¬ ∃ P : Component S, Over (i ≫ j) Q P := by
      rintro ⟨P,hp⟩
      obtain ⟨N,hn,hn'⟩ := (over_comp i j h k hd Q P).mp hp
      exact f ⟨P,(over_unique i h k hn hm) ▸ hn'⟩
    change coefficient (i ≫ j) L Q = coefficient j L M
    rw [coefficient,coefficient,dite_eq_right none,dite_eq_right f]
  have none : ¬ ∃ P : Component S, Over (i ≫ j) Q P := by
    rintro ⟨P,hp⟩
    obtain ⟨N,hn,_⟩ := (over_comp i j h k hd Q P).mp hp
    exact e ⟨N,hn⟩
  change coefficient (i ≫ j) L Q = coefficient i (restrict j k L) Q
  rw [coefficient,coefficient,dite_eq_right none,dite_eq_right e]

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
