module

public import Oka.GrauertLocalPair
public import Oka.GrauertProperSupport

/-! Grauert for Hausdorff complex analytic spaces. Both spaces may have nilpotents, arbitrary dimension, and no global countability hypothesis. Only the support must be proper. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}

variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [T2Space Y]

theorem grauert_hausdorff_on_support (a : Atlas A) (b : Atlas B) (h : ProperSupport f M)
    (m : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) := by
  let _ := a.locallyCompact
  let _ := b.locallyCompact
  apply coherent_of_basis
  intro p P hp
  obtain ⟨V,U,i,v,s,t,e⟩ := h.countable_pair a b p P hp
  let _ := V.isOpen.locallyCompactSpace
  let _ := (pre f V).isOpen.locallyCompactSpace
  let _ := U.isOpen.locallyCompactSpace
  refine ⟨V,i,v,coherent_via_iso (targetSourceIso u V U e q) ?_⟩
  exact grauert_on_support (targetSource u V U) (sub_atlas (sub_atlas a _) _)
    (sub_atlas b _) (h.targetSource V U e) (Open.coherent _ (Open.coherent _ m)) q

theorem grauert_hausdorff (a : Atlas A) (b : Atlas B) (h : IsProperMap f)
    (m : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  grauert_hausdorff_on_support u a b (properSupport_of_proper h M) m q

theorem grauert_of_presentations (a : LocalEmbeddings A) (b : LocalEmbeddings B)
    (h : ProperSupport f M) (m : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  grauert_hausdorff_on_support u a.atlas_of_local b.atlas_of_local h m q

theorem proper_coherent_hausdorff (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap f) {F : SheafOfModules.{0} A.R} (m : Coherent A.R F) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj F) :=
  grauert_hausdorff (liftReduced g) a b h m q
end Oka.Grauert
