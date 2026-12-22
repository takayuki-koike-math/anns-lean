module

public import ANNS.ChapterIII.MarkedPersistence

/-! # ANNS III.2.71–72. A section in an ideal gives a principal ideal on its domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}

namespace FiniteIdeal

theorem pull_comp (A : FiniteIdeal R) (i : T ⟶ R) (j : S ⟶ T) :
    A.pull (j ≫ i) = (A.pull i).pull j := by
  apply ext
  intro z
  exact congrArg (fun J : DefiningIdeal S => J.atPoint z) (extend_comp j i A.ideal)

theorem pull_id (A : FiniteIdeal R) : A.pull (𝟙 R) = A := by
  apply ext
  intro x
  exact congrArg (fun J : DefiningIdeal R => J.atPoint x) (extend_id A.ideal)

theorem local_section (s : Sections R.space ⊤) :
    Local (R := R) (fun x => Ideal.span {globalGerm R x s}) := by
  intro x
  refine ⟨⊤,trivial,1,fun _ => s,?_⟩
  intro y _
  rw [Set.range_const]
  rfl

def equation (s : Sections R.space ⊤) : FiniteIdeal R := realize (local_section s)

theorem equation_at (s : Sections R.space ⊤) (x : R.space) :
    (equation (R := R) s).atPoint x = Ideal.span {globalGerm R x s} :=
  (local_section s).stalk x

def generate (s : Sections R.space U) : FiniteIdeal (R.restrict U) :=
  equation (Pullback.read (inclusion R U) (show ⊤ ≤ pre (inclusion R U) U from
    fun y _ => y.property) s)

theorem generate_at (s : Sections R.space U) (y : U) :
    (generate (R := R) s).atPoint y =
      Ideal.span {Pullback.sharp (inclusion R U) y (germAt R y.property s)} := by
  rw [generate,equation_at]
  exact congrArg (fun a => Ideal.span {a}) (germ_read _ s (show y ∈ (⊤ : Opens U) from trivial))

theorem generate_le {s : Sections R.space U} (e : s ∈ A.ideal.onOpen U) :
    generate (R := R) s ≤ A.pull (inclusion R U) := by
  intro y
  rw [generate_at,pull_at,Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem _ (A.ideal.germ_mem y.property e)

theorem principal_generate (s : Sections R.space U) (y : U) :
    ((generate (R := R) s).atPoint y).IsPrincipal := by
  rw [generate_at]
  exact ⟨⟨_,rfl⟩⟩

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
