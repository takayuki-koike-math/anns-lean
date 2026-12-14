module

public import ANNS.ChapterI.NativeOpenPrimalGluing
public import ANNS.ChapterI.CechCochains

/-! # I.8.54: actual native bundle-valued Cech cochains

The components are genuine local tangent forms on finite intersections
of opens of a general manifold. The coboundary is the alternating sum of
actual restrictions, constructed through mathlib's cosimplicial complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι : Type*} (U : ι → Opens M)

def intersection {n : ℕ} (t : Fin (n+1) → ι) : Opens M :=
  ⟨{x | ∀ i,x ∈ U (t i)},by
    have h : IsOpen (⋂ i : Fin (n+1),(U (t i) : Set M)) :=
      isOpen_iInter_of_finite (fun i ↦ (U (t i)).isOpen)
    convert h using 1
    ext x
    simp⟩

def ambient : Opens M := ⨆ i,U i

theorem intersection_mem {n : ℕ} (t : Fin (n+1) → ι) (x : M) :
    x ∈ intersection U t ↔ ∀ i,x ∈ U (t i) := Iff.rfl

theorem intersection_le {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : Fin (n+1) → ι) :
    intersection U t ≤ intersection U (t ∘ f) := fun _ hx i ↦ hx (f i)

theorem intersection_le_ambient {q : ℕ} (t : Fin (q+1) → ι) :
    intersection U t ≤ ambient U := fun _ hx ↦ (le_iSup U (t 0)) (hx 0)

abbrev Cochain (p q : ℕ) := ∀ t : Fin (q+1) → ι,Open.Space A (intersection U t) p

theorem empty_component (p q : ℕ) (c : Cochain A U p q) (t : Fin (q+1) → ι)
    (h : ¬ (intersection U t : Set M).Nonempty) : c t=0 := by
  apply Open.ext A
  intro x hx
  exact (h ⟨x,hx⟩).elim

def cosimplicial (p : ℕ) : CosimplicialObject (ModuleCat ℂ) where
  obj n := ModuleCat.of ℂ (Cochain A U p n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun t ↦ Open.restriction A (intersection U t) (intersection U (t ∘ f.toOrderHom))
        (intersection_le U f.toOrderHom t) (c (t ∘ f.toOrderHom))
      map_add' a b := by funext t; exact map_add _ _ _
      map_smul' z a := by
        funext t
        change Open.restriction A _ _ _ (z • a (t ∘ f.toOrderHom))=
          z • Open.restriction A _ _ _ (a (t ∘ f.toOrderHom))
        exact map_smul _ _ _ }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact Open.restriction_refl A (intersection U t) (c t)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (Open.restriction_comp A (intersection U t) (intersection U (t ∘ g.toOrderHom))
      (intersection U (t ∘ (f ≫ g).toOrderHom)) (intersection_le U g.toOrderHom t)
      (intersection_le U f.toOrderHom (t ∘ g.toOrderHom))
      (c (t ∘ (f ≫ g).toOrderHom))).symm

def horizontalComplex (p : ℕ) : CochainComplex (ModuleCat ℂ) ℕ :=
  _root_.AlgebraicTopology.AlternatingCofaceMapComplex.obj (cosimplicial A U p)

def coboundary (p q : ℕ) : Cochain A U p q →ₗ[ℂ] Cochain A U p (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial A U p) q).hom

theorem coboundary_apply (p q : ℕ) (c : Cochain A U p q) (t : Fin (q+2) → ι) :
    coboundary A U p q c t=∑ i : Fin (q+2),(-1 : ℤ)^(i : ℕ) •
      Open.restriction A (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_square (p q : ℕ) :
    (coboundary A U p (q+1)).comp (coboundary A U p q)=0 :=
  ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial A U p) q)

def evaluation {p q : ℕ} (t : Fin (q+1) → ι) (x : M) :
    Open.Space A (intersection U t) p →ₗ[ℂ] ((TangentSpace 𝓘(ℝ,E) x) [⋀^Fin p]→L[ℝ] B x) :=
  (LinearMap.proj x).comp (Open.space A (intersection U t) p).subtype

theorem coboundary_apply_at (p q : ℕ) (c : Cochain A U p q)
    (t : Fin (q+2) → ι) {x : M} (hx : x ∈ intersection U t) :
    (coboundary A U p q c t).val x=∑ i : Fin (q+2),(-1 : ℤ)^i.val • (c (t ∘ i.succAbove)).val x := by
  rw [coboundary_apply]
  change evaluation A U t x (∑ i : Fin (q+2),(-1 : ℤ)^i.val •
    Open.restriction A (intersection U t) (intersection U (t ∘ i.succAbove)) _ (c (t ∘ i.succAbove)))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun a : (TangentSpace 𝓘(ℝ,E) x) [⋀^Fin p]→L[ℝ] B x ↦ ((-1 : ℤ)^i.val) • a)
    (Open.restriction_apply A (intersection U t) (intersection U (t ∘ i.succAbove))
      (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) hx)

end ANNS.NativeCechForms
