module

public import ANNS.ChapterIII.KodairaImmersion

/-! # ANNS III.2.136. The projective target for every finite-dimensional space, including the zero space -/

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


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L}

theorem no_projective_zero (p : ℙ ℂ (H 0)) : False :=
  p.rep_ne_zero (Subsingleton.elim _ _)

def emptyTarget : Atlas (ℙ ℂ (H 0)) where
  chart p := (no_projective_zero p).elim
  mem p := (no_projective_zero p).elim
  transition p := (no_projective_zero p).elim

def emptyTautological : HolBundle.Coordinates emptyTarget
    (Tautological.Fiber (E := H 0)) 1 where
  I := Empty
  U i := i.elim
  cover p := (no_projective_zero p).elim
  read i := i.elim
  write i := i.elim
  left i := i.elim
  right i := i.elim
  good i := i.elim

/-- In k coordinates the target has dimension k-1 when k is positive, and
is empty when k is zero. -/
def projective : (k : ℕ) → Atlas (ℙ ℂ (H k))
  | 0 => emptyTarget
  | n+1 => ProjectiveAtlas.standard n

def taut : (k : ℕ) → HolBundle.Object (projective k) 1
  | 0 => emptyTautological.object
  | n+1 => Tautological.bundle (basis n)

def hyperplaneLine (k : ℕ) := HolBundle.Line.dual (taut k)

def coords (σ : H n →ₗ[ℂ] Global L) (e : L.data.Frame T) (z : X) : H n :=
  fun i => evalFrame L e z (σ (Pi.single i 1))

/-- Homogeneous coordinates in every local frame, including the no-base-point condition. -/
def BySections (σ : H n →ₗ[ℂ] Global L) (F : X → ℙ ℂ (H n)) : Prop :=
  ∀ {T : Opens X},∀ (e : L.data.Frame T) (x : X),x ∈ T →
    ∃ h : coords σ e x ≠ 0,F x = Projectivization.mk ℂ _ h

theorem coords_eq (σ : H (n+1) →ₗ[ℂ] Global L) (e : L.data.Frame T) (x : X) :
    coords σ e x = vectorIn σ e x :=
  funext fun i => (vector_index σ e x i).symm

theorem bySections_iff {σ : H (n+1) →ₗ[ℂ] Global L} {F : X → Space n} :
    BySections σ F ↔ Defines σ F := by
  unfold BySections
  simp only [coords_eq]
  constructor
  · intro h z
    obtain ⟨i,hi⟩ := L.data.cover z
    obtain ⟨hn,he⟩ := h (L.data.localFrame i) z hi
    rw [he,coordinates_kernel σ _ hi hn]
  intro h T e z hz
  exact ⟨vector_ne_zero σ h.generates e hz,h.formula e hz⟩

/-- A map given by sections, with its holomorphic embedding and pullback identification. -/
structure Realizes (σ : H n →ₗ[ℂ] Global L) (F : X → ℙ ℂ (H n)) : Prop where
  sections : BySections σ F
  embedding : A.Embedding (projective n) F
  pull : Nonempty (((hyperplaneLine n).data.pullObject embedding.immersion.regular).data.Iso L.data)

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
