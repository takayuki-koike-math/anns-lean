module

public import ANNS.ChapterIII.KodairaSectionSpace

/-! # ANNS III.2.136. Systems of sections, evaluation hyperplanes and projective coordinates -/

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
variable {L} (σ : H (n+1) →ₗ[ℂ] Global L) {F : X → Space n}

def atFiber (x : X) := (ev L x).comp σ

def Generates : Prop := ∀ x, Surjective (atFiber σ x)

def vectorIn (e : L.data.Frame T) (x : X) : H (n+1) :=
  (row n).symm ((evalFrame L e x).comp σ)

theorem vector_pair (e : L.data.Frame T) (x : X) (v : H (n+1)) :
    vectorIn σ e x ⬝ᵥ v = evalFrame L e x (σ v) :=
  DFunLike.congr_fun ((row n).apply_symm_apply ((evalFrame L e x).comp σ)) v

theorem vector_index (e : L.data.Frame T) (x : X) (i : Fin (n+1)) :
    vectorIn σ e x i = evalFrame L e x (σ (Pi.single i 1)) := by
  rw [← vector_pair,dotProduct_single_one]

theorem vector_good (e : L.data.Frame T) (hx : x ∈ T) : A.Good (vectorIn σ e) x := by
  apply good_pi.mpr
  intro i
  simp only [vector_index]
  exact eval_good _ _ _ hx

theorem vector_ne_zero (h : Generates σ) (e : L.data.Frame T) (hx : x ∈ T) :
    vectorIn σ e x ≠ 0 := by
  obtain ⟨v,hv⟩ := h x (e.write x (fun _ => 1))
  intro he
  have ha := vector_pair σ e x v
  change _ = e.read x (atFiber σ x v) 0 at ha
  rw [he,zero_dotProduct,hv,e.read_write hx] at ha
  exact zero_ne_one ha

theorem coordinates_kernel (e : L.data.Frame T) (hx : x ∈ T) (hn : vectorIn σ e x ≠ 0) :
    kernelSpace (Projectivization.mk ℂ _ hn) = LinearMap.ker (atFiber σ x) := by
  rw [kernel_mk]
  ext v
  change vectorIn σ e x ⬝ᵥ v = 0 ↔ ev L x (σ v) = 0
  rw [vector_pair,eval_zero_iff L e hx]

theorem same_hyperplane {p q : Space n} (he : kernelSpace p = kernelSpace q) : p = q := by
  apply (hyperplanes n).injective
  unfold kernelSpace at he
  generalize (hyperplanes n) p = r at *
  generalize (hyperplanes n) q = s at *
  cases r
  cases s
  congr

theorem generates_of_onto (h : Interpolates L) (hs : Surjective σ) :
    Generates σ := fun x => (ev_surj L h x).comp hs

/-- The coordinate-independent condition that the point of projective space
is the hyperplane cut out by evaluation of the given system of sections. -/
def Defines (F : X → Space n) : Prop :=
  ∀ x, kernelSpace (F x) = LinearMap.ker (atFiber σ x)

theorem exists_map (h : Generates σ) : ∃ F : X → Space n,Defines σ F := by
  have ht : ∀ x : X,∃ p : Space n,kernelSpace p = LinearMap.ker (atFiber σ x) := by
    intro y
    obtain ⟨i,hi⟩ := L.data.cover y
    let e := L.data.localFrame i
    exact ⟨_, coordinates_kernel σ e hi (vector_ne_zero σ h e hi)⟩
  choose F hF using ht
  exact ⟨F,hF⟩

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
