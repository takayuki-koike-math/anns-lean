module

public import Oka.UniformStein

/-! Germwise testing of arbitrary submodules of a sheaf and the span of a coherent subsheaf on a Stein open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

variable (K : M.Submodule)

abbrev stalkImage (x : X) : JetInterpolation.Part c M x :=
  let _ := structureAt c K.toSheafOfModules x
  let _ := structureAt c M x
  LinearMap.range (FormalComparison.linear c x K.ι)

theorem into (s : Sec M U) (hs : s ∈ K.obj (op U)) (hp : p ∈ U) :
    ComplexStalk.germ c M hp s ∈ stalkImage c K p := by
  let t : Sec K.toSheafOfModules U := ⟨s,hs⟩
  exact ⟨ComplexStalk.germ c K.toSheafOfModules hp t,ComplexStalk.morph_germ c K.ι hp t⟩

theorem germ_test (s : Sec M U) :
    s ∈ K.obj (op U) ↔ ∀ p (hp : p ∈ U), ComplexStalk.germ c M hp s ∈ stalkImage c K p := by
  refine ⟨fun h _ hp => into c K s h hp,fun h => ?_⟩
  apply K.isSheaf s
  intro p hp
  obtain ⟨z,hz⟩ := h p hp
  obtain ⟨V,i,hv,t,rfl⟩ := ComplexStalk.repr z hp
  have e := (ComplexStalk.morph_germ c K.ι hv t).symm.trans hz
  obtain ⟨W,hw,j,l,k⟩ := ComplexStalk.common e
  refine ⟨W,homOfLE l,?_,hw⟩
  change rst M l s ∈ K.obj (op W)
  rw [← k]
  exact (show K.obj (op W) from rst K.toSheafOfModules j t).property

theorem le_stalkImage {L : M.Submodule} (h : ∀ U, K.obj (op U) ≤ L.obj (op U)) (x : X) :
    stalkImage c K x ≤ stalkImage c L x := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨V,i,hv,t,rfl⟩ := ComplexStalk.repr z (show x ∈ (⊤ : Opens X) from trivial)
  change ComplexStalk.morph _ _ _ _ ∈ _
  rw [ComplexStalk.morph_germ]
  exact into c L _ (h V (show K.obj (op V) from t).property) hv

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
include D

theorem stalkImage_stein (H : SteinOpen A U) (h : Coherent R K.toSheafOfModules) (hp : p ∈ U) :
    stalkImage c K p = familyAt c (fun t : Sec K.toSheafOfModules U => action K.ι U t) hp := by
  let _ := structureAt c K.toSheafOfModules p
  let _ := structureAt c M p
  have e := image_span c K.ι (id : Sec K.toSheafOfModules U → _) hp
  rw [open_span D c H h hp,← LinearMap.range_eq_map] at e
  exact e
end Oka.Grauert.Uniformity
