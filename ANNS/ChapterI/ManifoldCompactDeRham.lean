module

public import ANNS.ChapterI.ManifoldDeRhamComplex
public import ANNS.ChapterI.ManifoldTestExterior

/-! # Compact de Rham cohomology of the actual manifold LF test forms

The differential is the existing continuous exterior derivative on genuine
compactly supported sections. The forgetful map is induced by the actual
inclusion into all smooth forms, in every degree including zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldCompactDeRham
open ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

abbrev Space (p : ℕ) := (A.formCover (Fin p)).TestSpace K

def d (p : ℕ) : Space A K p →ₗ[ℂ] Space A K (p+1) := (testDCLM A K).toLinearMap

theorem d_square (p : ℕ) (f : Space A K p) : d A K (p+1) (d A K p f)=0 := testD_square A K f

def cycles (p : ℕ) : Submodule ℂ (Space A K p) := (d A K p).ker
instance instManifoldCompactDeRham1 (p : ℕ) : AddCommGroup (cycles A K p) := (cycles A K p).addCommGroup
instance instManifoldCompactDeRham2 (p : ℕ) : Module ℂ (cycles A K p) := (cycles A K p).module

def boundary (p : ℕ) : Space A K p →ₗ[ℂ] cycles A K (p+1) := (d A K p).codRestrict _ (d_square A K p)

def boundaries : (p : ℕ) → Submodule ℂ (cycles A K p)
  | 0 => ⊥
  | p+1 => (boundary A K p).range

def Cohomology (p : ℕ) := cycles A K p ⧸ boundaries A K p
instance instManifoldCompactDeRham3 (p : ℕ) : AddCommGroup (Cohomology A K p) := Submodule.Quotient.addCommGroup _
instance instManifoldCompactDeRham4 (p : ℕ) : Module ℂ (Cohomology A K p) := Submodule.Quotient.module _

def classOf (p : ℕ) : cycles A K p →ₗ[ℂ] Cohomology A K p := (boundaries A K p).mkQ

theorem classOf_surjective (p : ℕ) : Function.Surjective (classOf A K p) := (boundaries A K p).mkQ_surjective

theorem classOf_eq_iff (p : ℕ) (f g : cycles A K p) :
    classOf A K p f=classOf A K p g ↔ f-g ∈ boundaries A K p := Submodule.Quotient.eq _

def forgetForms (p : ℕ) : Space A K p →ₗ[ℂ] ManifoldDeRham.Space A p where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forgetForms_d (p : ℕ) (f : Space A K p) :
    forgetForms A K (p+1) (d A K p f)=ManifoldDeRham.d A p (forgetForms A K p f) := rfl

def forgetCycles (p : ℕ) : cycles A K p →ₗ[ℂ] ManifoldDeRham.cycles A p where
  toFun f := ⟨f.val.val,congrArg Subtype.val f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_boundaries (p : ℕ) : boundaries A K p ≤
    (ManifoldDeRham.boundaries A p).comap (forgetCycles A K p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨f,rfl⟩
    exact ⟨f.val,rfl⟩

def forget (p : ℕ) : Cohomology A K p →ₗ[ℂ] ManifoldDeRham.Cohomology A p :=
  (boundaries A K p).mapQ (ManifoldDeRham.boundaries A p) (forgetCycles A K p) (forget_boundaries A K p)

theorem forget_classOf (p : ℕ) (f : cycles A K p) :
    forget A K p (classOf A K p f)=ManifoldDeRham.classOf A p (forgetCycles A K p f) := rfl

end ANNS.ManifoldCompactDeRham
