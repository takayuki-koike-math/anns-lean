module

public import ANNS.ChapterII.LocalDRJetSupport
public import ANNS.ChapterII.LocalDRSupport
public import ANNS.ChapterI.BundleSmoothMultiplication
public import ANNS.ChapterI.ManifoldCompactCutoff

/-! # ANNS II.3.65, II.3.73. Testing the support of a current against compact tests away from a closed set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

namespace OpenCurrents
open Bundle BundleOpenCurrent

variable {r : ℕ} {F : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F) [T2Space X]

open Filter Topology ManifoldOpenPartitions

abbrev outside (K : Compacts X) : Opens X :=
  ⟨(K : Set X)ᶜ,K.isCompact.isClosed.isOpen_compl⟩

theorem test_near (K : Compacts X) (s : C.OpenTestSpace (outside K)) :
    VanishesNear C K s.val := by
  obtain ⟨L,hL,hs⟩ := s.property
  intro x hx
  have hxL : x ∉ L := fun h ↦ hL h hx
  filter_upwards [L.isCompact.isClosed.isOpen_compl.mem_nhds hxL] with y hy
  exact hs y hy

theorem test_away (K : Compacts X) (s : C.OpenTestSpace ⊤)
    (hs : VanishesNear C K s.val) :
    ∃ f : C.OpenTestSpace (outside K), C.openInclusion _ ⊤ le_top f = s := by
  obtain ⟨L,_,hL⟩ := s.property
  have hc : IsCompact (C.closedSupport s.val) := L.isCompact.of_isClosed_subset
    isClosed_closure ((C.mem_supported_iff L.isCompact.isClosed _).mp hL)
  have he : C.closedSupport s.val ⊆ (outside K : Set X) := by
    intro x hx hxK
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ (hs x hxK)
    exact hy' hy
  refine ⟨⟨s.val,⟨_,hc⟩,he,?_⟩,rfl⟩
  exact (C.mem_supported_iff hc.isClosed _).mpr Set.Subset.rfl

def restrictTests : StrongDual ℂ C.compatible →ₗ[ℂ] Current C ⊤ :=
  (Distribution.extend (C.openTestForget ⊤)).toLinearMap

omit [T2Space X] in
theorem restrictTests_apply (T : StrongDual ℂ C.compatible) (s : C.OpenTestSpace ⊤) :
    restrictTests C T s = T s.val := rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X]

theorem supported_iff (K : Compacts X) (T : Current C ⊤) :
    (weights C).support T ⊆ K ↔ ∀ f : C.OpenTestSpace ⊤, VanishesNear C K f.val → T f = 0 := by
  rw [(weights C).supported_iff _ K K.isCompact.isClosed]
  change restriction C (outside K) ⊤ le_top T = 0 ↔ _
  constructor
  · intro h f hf
    obtain ⟨s,rfl⟩ := test_away C K f hf
    exact DFunLike.congr_fun h s
  · intro h
    exact ContinuousLinearMap.ext fun s ↦ h _ (test_near C K s)

theorem compactRestriction (T : StrongDual ℂ C.compatible) :
    restrictTests C T ∈ (weights C).compact := by
  obtain ⟨K,hK⟩ := functional_support C T
  exact K.isCompact.of_isClosed_subset ((weights C).support_closed _)
    ((supported_iff C K _).mpr fun f hf ↦ hK f.val hf)

end OpenCurrents

end ANNS.ChapterII.LocalDeRham
