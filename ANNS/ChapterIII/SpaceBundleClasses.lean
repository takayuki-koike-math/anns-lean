module

public import ANNS.ChapterIII.SpaceBundleIso
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS III.2.58. Classification by the section sheaf, including rank zero and the Picard group -/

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

open OrderedCech.Comparison

variable (h : IsComplexSpace X) (hr : Reduced X)

def isomorphisms (h : IsComplexSpace X) (hr : Reduced X) (r : ℕ) :
    Setoid (Object X r) where
  r P Q := P.Isomorphic h Q
  iseqv := {
    refl P := (Object.iso_sections h hr).mpr ⟨Iso.refl _⟩
    symm := fun e ↦ (Object.iso_sections h hr).mpr
      (((Object.iso_sections h hr).mp e).map Iso.symm)
    trans := by
      intro P Q L e d
      obtain ⟨a⟩ := (Object.iso_sections h hr).mp e
      obtain ⟨b⟩ := (Object.iso_sections h hr).mp d
      exact (Object.iso_sections h hr).mpr ⟨a ≪≫ b⟩ }

def BundleClasses (h : IsComplexSpace X) (hr : Reduced X) (r : ℕ) :=
  Quotient (isomorphisms h hr r)

def bundleClass (P : Object X r) : BundleClasses h hr r :=
  Quotient.mk (isomorphisms h hr r) P

theorem bundle_eq (P Q : Object X r) :
    bundleClass h hr P = bundleClass h hr Q ↔ P.Isomorphic h Q := Quotient.eq

def sections (r : ℕ) : BundleClasses h hr r → RankDescent.Classes X.space.toRingedSpace r :=
  Quotient.lift (s := isomorphisms h hr r) (fun P ↦ ofModule P.rank)
    (fun P Q e ↦ (module_eq P.rank Q.rank).mpr ((Object.iso_sections h hr).mp e))

theorem proposition_2_58 (r : ℕ) : Function.Bijective (sections h hr r) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro P Q e
    exact (bundle_eq h hr P Q).mpr
      ((Object.iso_sections h hr).mpr ((module_eq P.rank Q.rank).mp e))
  · intro x
    refine Quotient.inductionOn x ?_
    intro M
    exact ⟨bundleClass h hr (ofData h (Frames.ofRank M.property).transition),
      (module_eq _ M.property).mpr (Object.from_rank h M.property)⟩

def classification (r : ℕ) :
    BundleClasses h hr r ≃ RankDescent.Classes X.space.toRingedSpace r :=
  Equiv.ofBijective _ (proposition_2_58 h hr r)

theorem classification_apply (P : Object X r) :
    classification h hr r (bundleClass h hr P) = ofModule P.rank := rfl

theorem classification_symm {M : Modules.Mod X.space.toRingedSpace} (hm : Modules.Rank M r) :
    (classification h hr r).symm (ofModule hm) =
      bundleClass h hr (ofData h (Frames.ofRank hm).transition) := by
  rw [Equiv.symm_apply_eq,classification_apply]
  exact (module_eq _ _).mpr ((Object.from_rank h hm).map Iso.symm)

def lines : BundleClasses h hr 1 ≃ Pic X.space.toRingedSpace :=
  (classification h hr 1).trans (pic _)

def lineCech : BundleClasses h hr 1 ≃ Global (units X.space.toRingedSpace) 1 :=
  (lines h hr).trans (remark_3_104 _).toEquiv

theorem lineCech_apply (P : Object X 1) :
    lineCech h hr (bundleClass h hr P) = P.A.frames.line.atlas.cech :=
  lineClassification_apply P.A

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
