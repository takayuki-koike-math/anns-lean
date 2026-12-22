module

public import ANNS.ChapterIII.ToroidalDescendingUnits

/-! # ANNS III.2.202. Comparison over different covers by the common intersection refinement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}

variable {C D : Cycle (structureAtlas R θ) U} {F G : Factor (periods a θ)}
variable {S : Frames C} {T : Frames D}


def common (U : I → Opens X) (V : J → Opens X) (s : I × J) : Opens X := U s.1 ⊓ V s.2

theorem common_cover {U : I → Opens X} {V : J → Opens X}
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) : iSup (common U V) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨(indexAt hu x,indexAt hv x),index_mem hu _,index_mem hv _⟩

def leftRef (U : I → Opens X) (V : J → Opens X) :
    Refinement (X:=TopCat.of X) U (common U V) := ⟨Prod.fst,fun _ => inf_le_left⟩

def rightRef (U : I → Opens X) (V : J → Opens X) :
    Refinement (X:=TopCat.of X) V (common U V) := ⟨Prod.snd,fun _ => inf_le_right⟩

def Frames.restrict (S : Frames C) (r : Refinement (X:=TopCat.of (Space R θ)) U V) :
    Frames (C.restrict r) where
  t i := S.t (r.index i)
  hol i x hx := S.hol _ x (r.le i hx)
  nz i x hx := S.nz _ x (r.le i hx)
  change i j x hi hj := S.change _ _ x (r.le i hi) (r.le j hj)

theorem Frames.Acts.restrict (h : S.Acts F) (r : Refinement (X:=TopCat.of (Space R θ)) U V) :
    (S.restrict r).Acts F :=
  fun k i x hx => h k _ x (r.le i hx)

theorem compare {D' : Cycle (structureAtlas R θ) V} {T' : Frames D'}
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) (s : S.Acts F) (t : T'.Acts G) :
    C.bundle hu = D'.bundle hv ↔ F.Cobordant G := by
  let r := leftRef U V
  let l := rightRef U V
  have h := common_cover hu hv
  rw [← C.restrict_bundle hu r h,← D'.restrict_bundle hv l h]
  exact ⟨Frames.cobordant_of_eq h (s.restrict r) (t.restrict l),
    Frames.eq_of_cobordant h (s.restrict r) (t.restrict l)⟩

abbrev Lines (R : Windows a) (θ : ℝ) := BundleClasses (structureAtlas R θ) 1
/-- A presentation by a factor, witnessed by actual local frames on the logarithmic cover. -/
def Presents (F : Factor (periods a θ)) (L : Lines R θ) : Prop :=
  ∃ (I : Type) (U : I → Opens (Space R θ)) (hu : iSup U = ⊤)
    (C : Cycle (structureAtlas R θ) U) (S : Frames C),S.Acts F ∧ C.bundle hu = L

theorem classify {L M : Lines R θ} (p : Presents F L) (q : Presents G M) :
    L = M ↔ F.Cobordant G := by
  obtain ⟨_,_,hu,_,_,s,rfl⟩ := p
  obtain ⟨_,_,hv,_,_,t,rfl⟩ := q
  exact compare hu hv s t

theorem factor_exists (L : Lines R θ) : ∃ F,Presents F L := by
  obtain ⟨I,U,hu,C,rfl⟩ := Cycle.represent L
  obtain ⟨S⟩ := C.frames hu
  obtain ⟨F,hF⟩ := Frames.factor hu S
  exact ⟨F,I,U,hu,C,S,hF,rfl⟩

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
