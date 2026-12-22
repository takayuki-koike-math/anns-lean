module

public import ANNS.ChapterIII.FrameOneOne
public import ANNS.ChapterIII.IntegrationSupport

/-! # ANNS III.2.96. Bidegrees and positivity on actual smooth test forms via the realization of III.1 -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


def atPoint (g : Form h a C k) (x : R.space) : Frame.Alt n k :=
  localForm h a C g x (a.coord x x)

def HasType (r t : ℕ) (g : Form h a C k) : Prop :=
  ∀ x,∃ v : Alg n,ofType r t v ∧ atPoint h a C g x = Frame.realize k v

def Strong (r : ℕ) (g : Form h a C k) : Prop :=
  ∀ x,∃ v : Alg n,StrongAt r v ∧ atPoint h a C g x = Frame.realize k v

def Weak (r : ℕ) (g : Form h a C k) : Prop :=
  ∀ x,∃ v : Alg n,ofType r r v ∧ SemipositiveAt (n - r) v ∧
    atPoint h a C g x = Frame.realize k v

def PureCurrent (i j d : ℕ) (T : StrongDual ℂ (Test h a C K d)) : Prop :=
  d + i + j = n * 2 ∧
  ∀ (r t : ℕ),r + t = d → (r+i,t+j) ≠ (n,n) →
    ∀ f : Test h a C K d,HasType h a C r t f.val → T f = 0

def PositiveCurrent (r : ℕ) (T : StrongDual ℂ (Test h a C K (r * 2))) : Prop :=
  ∀ f : Test h a C K (r * 2),Strong h a C r f.val → 0 ≤ T f

theorem density_frame (g : Form h a C (p * 2)) (y : s.domain.space) (z : Model p)
    (hz : z ∈ (coord b y).target) :
    ∃ L : H p →L[ℂ] H n,s.density h a b C g y z =
      atPoint h a C g (s.project ((coord b y).symm z)) (fun i ↦ L (Frame.paired p i)) :=
  ⟨_,s.density_complex h a b C y _ g hz (a.mem _)⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
