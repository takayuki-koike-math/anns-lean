module

public import Oka.CutAssembly

/-! An absolute hypothesis about the section spaces of one sheaf, independent of any base or morphism. Transport of the compact-open action by pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cech
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f} {sm : Montel.Smooth B}
variable {M : SheafOfModules.{0} A.R}
variable {U L : Opens X} {p : Y} {V W O : Opens Y}
variable {I : Type} {l : List I} {Ω Λ : I → Opens X} {n : ℕ}
open Montel Summation


/-- Fréchet data solely on sections on the source space. -/
structure Topologies (A : Functions X) (M : SheafOfModules.{0} A.R) where
  S : ∀ U, Space (Sec M U)
  res : ∀ {U L : Opens X} (k : L ≤ U), (S U).cont (S L) (rest M k)
  real : ∀ {U : Opens X} (r : ℝ) (a : Coeff A.R U), (∀ x : U, A.ev x a = (r:ℂ)) →
    let _ := (S U).real
    ∀ x : Sec M U, r • x = a • x
  mul : ∀ U, let _ := (S U).metric; ContinuousConstSMul (Coeff A.R U) (Sec M U)
  probe : ∀ U, let _ := (S U).metric; Probes (Sec M U)
  norm : ∀ U, let _ := (S U).real
    let _ := (S U).metric
    ∀ i (r : ℝ) (x : Sec M U), 0 ≤ r →
      ‖(probe U).j (r • x) i‖ = r * ‖(probe U).j x i‖
  joint : ∀ U, let _ := (S U).metric
    ∀ (a : ℕ → Coeff A.R U) (x : ℕ → Sec M U) (z : Sec M U), UniformNull A a →
      Tendsto x atTop (𝓝 z) → Tendsto (fun n => a n • x n) atTop (𝓝 0)

def liftScalar (g : Map A B f) (i : U ≤ pre f V) (a : Coeff B.R V) :=
  ρ A.R i (pull g.ringMap V a)

theorem ev_lift (g : Map A B f) (i : U ≤ pre f V) (a : Coeff B.R V) (x : U) :
    A.ev x (liftScalar g i a) = B.ev ⟨f x,i x.property⟩ a := by
  rw [liftScalar,A.res,g.ev]

theorem null_lift (g : Map A B f) (i : U ≤ pre f V)
    {a : ℕ → Coeff B.R V} (h : UniformNull B a) :
    UniformNull A (fun n => liftScalar g i (a n)) := by
  intro K
  let F (x : U) : V := ⟨f x,i x.property⟩
  have hf : Continuous F :=
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  let L := K.map F hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp (h L))
  intro n
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖A.ev x.val _‖ ≤ _
  rw [ev_lift]
  exact ContinuousMap.norm_coe_le_norm (samples B V (a n) L) ⟨F x,mem_image_of_mem F x.property⟩

namespace Topologies
variable (T : Topologies A M)

def induced (T : Topologies A M) (sm : Smooth B) (g : Map A B f) : Sections sm g M where
  S := T.S
  res := T.res
  over := by
    intro U V i
    let _ := scalarsOver g M i
    let _ := (T.S U).metric
    let _ := (T.S U).real
    let _ := T.mul U
    have e (r : ℝ) (x : Sec M U) : r • x = Compact.scalar sm V r • x :=
      T.real r (liftScalar g i (Compact.scalar sm V r))
        (fun x => by rw [ev_lift,Compact.ev_scalar]) x
    refine ⟨⟨T.S U,e,⟨fun a => ?_⟩,T.probe U,?_,?_⟩,rfl⟩
    · exact continuous_const_smul (liftScalar g i a)
    · intro j r x hr
      rw [← e]
      exact T.norm _ _ _ _ hr
    · intro a x z ha hx
      exact T.joint _ _ x z (null_lift g i ha) hx

def MontelRestriction : Prop :=
  ∀ {U L : Opens X} (k : L ≤ U), SteinOpen A U → SteinOpen A L →
    IsCompact (closure (L : Set X)) → closure (L : Set X) ⊆ U →
    CompactMap (T.S U) (T.S L) (rest M k)

def GraphDivision : Prop :=
  ∀ {U L : Opens X} (k : L ≤ U), SteinOpen A U →
    ∀ s : Coeff A.R U, OpenCut A s k →
      Graph (T.S U) (T.S L) (termAxis M s k)

end Topologies

def Analytic (A : Functions X) (M : SheafOfModules.{0} A.R) :=
  ∃ T : Topologies A M, T.MontelRestriction ∧ T.GraphDivision

end Oka.Grauert.Cut
