module

public import ANNS.ChapterII.ContinuousAtlasGauge
public import ANNS.ChapterI.LineClassification

/-! # ANNS II.3.86. Classification of actual bundles over X

No separation, connectivity or local contractibility hypothesis is used
for the transition classification. Paracompactness and Hausdorffness
enter only when applying the exponential sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

def dataClass (c : Cocycle ι X G) : DataClasses X G :=
  Quotient.mk (gaugeSetoid X G) ⟨ι,c⟩

def toCechClass (X : TopCat.{0}) (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : DataClasses X G → Global (sheaf X G) 1 :=
  Quotient.lift (fun a ↦ cech a.data) (fun _ _ h ↦ cech_eq_iff_gauge.mpr h)

def dataEquiv (X : TopCat.{0}) (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : DataClasses X G ≃ Global (sheaf X G) 1 := by
  refine Equiv.ofBijective (toCechClass X G) ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun _ _ h ↦ Quotient.sound (cech_eq_iff_gauge.mp h)
  · intro x
    obtain ⟨D,z,rfl⟩ := global_rep (sheaf X G) 1 x
    obtain ⟨a,ha,rfl⟩ := cl_surj z
    exact ⟨dataClass (data D.total a ha),cech_data D.total a ha⟩

def bundleEquiv (X : TopCat.{0}) (G F : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [FaithfulSMul G F] : BundleClasses X G F ≃ Global (sheaf X G) 1 :=
  (mini_exercise_7_26 X G F).trans (dataEquiv X G)

variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]

def bundleClass (P : Presentation X G F) : BundleClasses X G F :=
  Quotient.mk (isoSetoid X G F) P

theorem bundleEquiv_apply (P : Presentation X G F) :
    bundleEquiv X G F (bundleClass P) = cech P.atlas.cocycle := rfl

theorem cech_eq_iff_iso (P Q : Presentation X G F) :
    cech P.atlas.cocycle = cech Q.atlas.cocycle ↔ P.atlas.Isomorphic Q.atlas :=
  cech_eq_iff_gauge.trans (P.atlas.isomorphic_iff Q.atlas).symm

def glue (hu : iSup U = ⊤) (a : A (sheaf X G) U 1) (ha : d (sheaf X G) U 1 a = 0)
    (F : Type) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Presentation X G F :=
  (Datum.mk ι (data hu a ha)).bundle F

theorem bundleEquiv_glue (hu : iSup U = ⊤) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) :
    bundleEquiv X G F (bundleClass (glue hu a ha F)) = leg (sheaf X G).obj 1 hu (cl a ha) :=
  cech_data hu a ha

def lineEquiv (X : TopCat.{0}) : LineClass.Lines X ≃ Global (units X) 1 :=
  bundleEquiv X ℂˣ ℂ

def example_3_86_lines (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] :
    LineClass.Lines X ≃ Hs (GX X ℤ) 2 :=
  (lineEquiv X).trans (example_3_86 X).toEquiv

variable [T2Space X] [ParacompactSpace X]

def chern (c : Cocycle ι X ℂˣ) : Hs (GX X ℤ) 2 :=
  firstChern (total c) (edges c) (closed c)

theorem chern_eq_iff_gauge (c : Cocycle ι X ℂˣ) (e : Cocycle κ X ℂˣ) :
    chern c = chern e ↔ GaugeRelated c e :=
  (example_3_86 X).injective.eq_iff.trans cech_eq_iff_gauge

theorem example_3_86_apply (P : Presentation X ℂˣ ℂ) :
    example_3_86_lines X (bundleClass P) = chern P.atlas.cocycle := rfl

theorem chern_eq_iff_isomorphic (P Q : Presentation X ℂˣ ℂ) :
    chern P.atlas.cocycle = chern Q.atlas.cocycle ↔ P.atlas.Isomorphic Q.atlas :=
  (chern_eq_iff_gauge _ _).trans (P.atlas.isomorphic_iff Q.atlas).symm

theorem firstChern_glue (hu : iSup U = ⊤) (a : A (units X) U 1)
    (ha : d (units X) U 1 a = 0) :
    example_3_86_lines X (bundleClass (glue hu a ha ℂ)) = firstChern hu a ha :=
  congrArg (example_3_86 X) (cech_data hu a ha)

end ANNS.ChapterII.ContinuousAtlas
