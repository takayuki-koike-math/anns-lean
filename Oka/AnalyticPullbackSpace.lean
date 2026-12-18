module

public import Oka.AnalyticEqualizerCoherence
public import Oka.AnalyticEqualizerUniversal
public import Oka.ProductAtlas
public import Oka.ProductPairing

/-! The closed coincidence space in the product, with the unreduced analytic quotient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)

abbrev alongLeft := (fstMap a c).comp u
abbrev alongRight := (sndMap a c).comp v

abbrev ideal := AnalyticEqualizer.equations (alongLeft u a c) (alongRight v a c)

abbrev space := AnalyticEqualizer.carrier (alongLeft u a c) (alongRight v a c)

theorem mem (w : X × Z) : w ∈ space u v a c ↔ f w.1 = r w.2 :=
  AnalyticEqualizer.mem (alongLeft u a c) (alongRight v a c)

abbrev first : TopCat.of (space u v a c) ⟶ TopCat.of X :=
  Restriction.inclusion (space u v a c) ≫ Cartesian.left X Z
abbrev second : TopCat.of (space u v a c) ⟶ TopCat.of Z :=
  Restriction.inclusion (space u v a c) ≫ Cartesian.right X Z

theorem square_points (p : space u v a c) :
    f (first u v a c p) = r (second u v a c p) := (mem u v a c p.val).mp p.property

theorem graph : Topology.IsEmbedding
    (fun p : space u v a c => (first u v a c p,second u v a c p)) :=
  Topology.IsEmbedding.subtypeVal

theorem points (x : X) (z : Z) (t : f x = r z) :
    ∃ p : space u v a c, first u v a c p = x ∧ second u v a c p = z :=
  ⟨⟨(x,z),(mem u v a c (x,z)).mpr t⟩,rfl,rfl⟩

abbrev sheaf := AnalyticEqualizer.sheaf (alongLeft u a c) (alongRight v a c)

abbrev reduced := (product a c).induced (space u v a c)

variable [T2Space Y] (b : Atlas B)

abbrev thick := AnalyticEqualizer.thick (alongLeft u a c) (alongRight v a c)
  (Cartesian.atlas a c) b

abbrev inclusion := AnalyticEqualizer.embed (alongLeft u a c) (alongRight v a c)
  (Cartesian.atlas a c) b

abbrev topMap := (inclusion u v a c b).comp (liftReduced (fstMap a c))

abbrev vertical := (inclusion u v a c b).comp (liftReduced (sndMap a c))

abbrev quotient (p : space u v a c) :
    baseStalk (product a c) p.val →+* stalk (sheaf u v a c) p :=
  pullAt (inclusion u v a c b) p

theorem quotient_surjective (p : space u v a c) :
    Function.Surjective (quotient u v a c b p) :=
  AnalyticEqualizer.surjective (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b p

theorem quotient_kernel (p : space u v a c) :
    RingHom.ker (quotient u v a c b p) = ideal u v a c p.val :=
  AnalyticEqualizer.kernel (alongLeft u a c) (alongRight v a c) (Cartesian.atlas a c) b p
end Oka.Grauert.AnalyticPullback
