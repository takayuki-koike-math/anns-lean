module

public import ANNS.ChapterI.SimplexExtensionIndependence
public import ANNS.ChapterI.SimplexFaceIdentities

/-! # Smooth singular simplices as actual maps on the closed standard simplex

An extension is required to exist, but is not part of the simplex data.
Equality is equality of the maps on the closed simplex. The integration
current is independent of the extension chosen to define it.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold BigOperators

namespace ANNS.SmoothSingular
open ManifoldSimplexCurrents

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def Simplex (n : ℕ) := {f : SimplexCurrents.simplex n → M //
  ∃ σ : NearSimplex E M n,∀ x : SimplexCurrents.simplex n,σ.map x=f x}

variable {E M} {n : ℕ}

def ofNear (σ : NearSimplex E M n) : Simplex E M n := ⟨fun x ↦ σ.map x,σ,fun _ ↦ rfl⟩

def extension (σ : Simplex E M n) : NearSimplex E M n := σ.property.choose

theorem extension_apply (σ : Simplex E M n) (x : SimplexCurrents.simplex n) :
    (extension σ).map x=σ.val x := σ.property.choose_spec x

theorem ofNear_extension (σ : Simplex E M n) : ofNear (extension σ)=σ :=
  Subtype.ext (funext (extension_apply σ))

theorem continuous (σ : Simplex E M n) : Continuous σ.val := by
  have h : (fun x : SimplexCurrents.simplex n ↦ (extension σ).map x)=σ.val := funext (extension_apply σ)
  rw [← h]
  exact (extension σ).smooth.continuousOn.comp_continuous continuous_subtypeVal
    (fun x ↦ (extension σ).contains x.property)

def face (σ : Simplex E M (n+1)) (j : Fin (n+2)) : Simplex E M n :=
  ⟨fun x ↦ σ.val ⟨SimplexCurrents.face n j x,SimplexCurrents.face_mem n j x.property⟩,
    faceSimplex (extension σ) j,fun x ↦ extension_apply σ
      ⟨SimplexCurrents.face n j x,SimplexCurrents.face_mem n j x.property⟩⟩

theorem face_ofNear (σ : NearSimplex E M (n+1)) (j : Fin (n+2)) :
    face (ofNear σ) j=ofNear (faceSimplex σ j) := rfl

theorem face_comp_ordered (σ : Simplex E M (n+2)) (i : Fin (n+2)) (j : Fin (n+3))
    (h : j.val ≤ i.val) :
    face (face σ j) i=face (face σ i.succ) (j.castLT (lt_of_le_of_lt h i.isLt)) := by
  apply Subtype.ext
  funext x
  apply congrArg σ.val
  apply Subtype.ext
  exact congrFun (SimplexCurrents.face_comp_ordered n i j h) x

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def current (σ : Simplex E M n) : StrongDual ℂ (SmoothForms (m := n) A) :=
  ManifoldSimplexCurrents.current A (extension σ)

theorem current_ofNear (σ : NearSimplex E M n) :
    current A (ofNear σ)=ManifoldSimplexCurrents.current A σ := by
  apply current_eq_of_eqOn
  intro x hx
  exact extension_apply (ofNear σ) ⟨x,hx⟩

theorem current_face (σ : Simplex E M (n+1)) (j : Fin (n+2)) :
    current A (face σ j)=ManifoldSimplexCurrents.current A (faceSimplex (extension σ) j) := by
  have h : face σ j=ofNear (faceSimplex (extension σ) j) := by
    rw [← face_ofNear,ofNear_extension]
  rw [h,current_ofNear]

theorem stokes (σ : Simplex E M (n+1)) (η : SmoothForms (m := n) A) :
    current A σ (ManifoldExteriorDerivative.smoothDCLM A η)=
      ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • current A (face σ j) η := by
  rw [current,ManifoldSimplexCurrents.stokes]
  simp only [ManifoldSimplexCurrents.boundaryCurrent,sum_apply,smul_apply,current_face]

end ANNS.SmoothSingular
