module

public import ANNS.ChapterIII.KodairaUniformJets
public import ANNS.ChapterIII.KodairaStrata
public import ANNS.ChapterIII.HolomorphicSectionSpace

/-! # ANNS III.2.136. Line bundles on open subsets and tensor powers in compatible frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

/-- A restriction of a line bundle, recorded in ordinary holomorphic frames. -/
structure AlongOpen (L : HolBundle.Object A 1) {U : Opens X}
    (M : HolBundle.Object (A.openAtlas U) 1) where
  iso : ∀ y : U, M.V y ≃ₗ[ℂ] L.V y.val
  charts : ∀ y : U, ∃ (T : Opens X) (D : Opens U) (e : L.data.Frame T) (f : M.data.Frame D),
    y.val ∈ T ∧ y ∈ D ∧ ∀ (z : U) (h : z.val ∈ T) (k : z ∈ D) (i : Fin 1),
      iso z (f.basis ⟨z,k⟩ i) = e.basis ⟨z.val,h⟩ i

namespace AlongOpen

def ofPull (L : HolBundle.Object A 1) (U : Opens X) :
    AlongOpen L (L.data.pullObject (Lift.projection A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)) where
  iso y := LinearEquiv.refl ℂ (L.V y.val)
  charts y := by
    let a := LocalIsomorphism.original L.data (Subtype.val : U → X) y
    let u := U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    let d := LocalIsomorphism.lifted L.data u y
    have hy := LocalIsomorphism.lifted_mem u L.data y
    refine ⟨_,_,a.frame,d.frame,a.valid (LocalIsomorphism.lifted_source u y hy),
      d.valid hy,fun z h k i => ?_⟩
    rw [← d.frame.column k,← a.frame.column h]
    exact L.data.pullDisplay_write (Lift.projection A u) a y z k _

def unitFrame (A : Atlas X) : (HolBundle.Line.trivial A).data.Frame ⊤ where
  basis _ := Pi.basisFun ℂ (Fin 1)
  sections j := by
    apply ((HolBundle.Line.trivial A).data.section_criterion _
      (fun _ => (Pi.basisFun ℂ (Fin 1)) j) (fun _ => rfl)).mpr
    exact fun _ _ => ProductBundle.good_iff.mpr (good_const _)

def unit (A : Atlas X) (U : Opens X) :
    AlongOpen (HolBundle.Line.trivial A) (HolBundle.Line.trivial (A.openAtlas U)) where
  iso _ := LinearEquiv.refl ℂ (H 1)
  charts _ := ⟨⊤,⊤,unitFrame A,unitFrame _,trivial,trivial,fun _ _ _ _ => rfl⟩

def tensor (a : AlongOpen L M) (b : AlongOpen L' M') :
    AlongOpen (HolBundle.Line.tensor L L') (HolBundle.Line.tensor M M') where
  iso y := TensorProduct.congr (a.iso y) (b.iso y)
  charts y := by
    obtain ⟨T,D,e,f,ht,hd,ha⟩ := a.charts y
    obtain ⟨S,E,g,k,hs,he,hb⟩ := b.charts y
    refine ⟨_,_,frameTensor L L' e g,frameTensor M M' f k,⟨ht,hs⟩,⟨hd,he⟩,
      fun z h h' l => ?_⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 1) (n := 1)).surjective l
    rw [frameTensor_apply,frameTensor_apply]
    exact congrArg₂ (fun x y => x ⊗ₜ[ℂ] y) (ha z h.1 h'.1 i) (hb z h.2 h'.2 j)

def power (a : AlongOpen L M) (m : ℕ) :
    AlongOpen (HolBundle.Line.power L m) (HolBundle.Line.power M m) := by
  induction m with
  | zero => exact unit A U
  | succ m ih => exact ih.tensor a

end AlongOpen

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
