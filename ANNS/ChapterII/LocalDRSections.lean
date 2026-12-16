module

public import ANNS.ChapterII.LocalDRDiagram

/-! # ANNS II.3.65, II.3.73. The augmentation on arbitrary opens. -/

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
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram

variable (D : Diagram E X)

attribute [local instance] ANNS.ChapterII.sections_additive

def value {U : Opens X} (s : Sec (Coeff X) D.H0 U) : (D.P 0).obj U :=
  D.ι.val.app (op U) s

theorem value_injective (U : Opens X) : Function.Injective (D.value (U := U)) :=
  (mono_iff_sections_injective _ D.ι).mp inferInstance U

theorem value_res (i : V ≤ U) (s : Sec (Coeff X) D.H0 U) :
    D.value (U := V) (D.H0.val.map (homOfLE i).op s) =
      (D.P 0).restriction V U i (D.value s) :=
  ConcreteCategory.congr_hom (D.ι.val.naturality (homOfLE i).op) s

theorem value_range (s : (D.P 0).obj U) :
    s ∈ Set.range (D.value (U := U)) ↔ (D.d 0).component U s = 0 := by
  let F := SheafOfModules.evaluation.{0} (Coeff X) (op U)
  let T := ShortComplex.mk D.ι (D.K.d 0 1) (kernel.condition _)
  have he : (T.map F).Exact :=
    (T.exact_of_f_is_kernel (kernelIsKernel _)).map_of_mono_of_preservesKernel F
      (show Mono D.ι by infer_instance) inferInstance
  change s ∈ LinearMap.range (F.map D.ι).hom ↔ _
  rw [show LinearMap.range (F.map D.ι).hom = LinearMap.ker (F.map (D.K.d 0 1)).hom
    from he.moduleCat_range_eq_ker, K_d]
  rfl

theorem value_closed (s : Sec (Coeff X) D.H0 U) : (D.d 0).component U (D.value s) = 0 :=
  (D.value_range _).mp ⟨s,rfl⟩

variable {D} {B : Diagram E X}

structure Morphism (D B : Diagram E X) where
  f : ∀ n, LinearOpenPresheaf.Hom (D.P n) (B.P n)
  comm : ∀ n U (s : (D.P n).obj U),
    (B.d n).component U ((f n).component U s) =
    (f (n+1)).component U ((D.d n).component U s)

namespace Morphism
variable (φ : Morphism D B)

def map : D.K ⟶ B.K :=
  CochainComplex.ofHom (fun n ↦ (D.w n).map (B.w n) (φ.f n)) (by
    intro n
    rw [K_d,K_d]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    exact ConcreteCategory.hom_ext _ _ (φ.comm n U.unop))

def aug : D.H0 ⟶ B.K.X 0 := D.ι ≫ φ.map.f 0

theorem aug_zero : φ.aug ≫ B.K.d 0 1 = 0 := by
  rw [aug,Category.assoc,φ.map.comm,← Category.assoc,D.exact₀.choose,zero_comp]

theorem aug_apply (s : Sec (Coeff X) D.H0 U) :
    (φ.aug.val.app (op U) s : (B.P 0).obj U) = (φ.f 0).component U (D.value s) := rfl


/-- On each open set, degree-zero closed sections correspond exactly. -/
structure Identifies : Prop where
  inj : ∀ (U : Opens X) (s t : (D.P 0).obj U),
    (D.d 0).component U s = 0 → (D.d 0).component U t = 0 →
    (φ.f 0).component U s = (φ.f 0).component U t → s = t
  onto : ∀ (U : Opens X) (t : (B.P 0).obj U),
    (B.d 0).component U t = 0 →
    ∃ s, (D.d 0).component U s = 0 ∧ (φ.f 0).component U s = t

theorem mono (h : φ.Identifies) : Mono φ.aug := by
  apply (mono_iff_sections_injective _ _).mpr
  intro U s t he
  exact D.value_injective U (h.inj U _ _ (D.value_closed s) (D.value_closed t) he)

theorem resolution (h : φ.Identifies) (k : B.Primitives) :
    LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K φ.aug where
  terms := (B.resolution k).terms
  mono := (mono_iff_injective_stalkMap _).mp (φ.mono h)
  augmentation := φ.aug_zero
  first := by
    rw [K_d]
    apply stalk_lift
    intro U x hx s hs
    obtain ⟨a,ha,rfl⟩ := h.onto U s hs
    obtain ⟨t,rfl⟩ := (D.value_range _).mpr ha
    exact ⟨U,hx,le_rfl,t,((B.P 0).restriction_refl U _).symm⟩
  primitive := (B.resolution k).primitive

end Morphism
end Diagram

end ANNS.ChapterII.LocalDeRham
