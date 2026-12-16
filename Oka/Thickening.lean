module

public import Oka.SteinTransport
public import Oka.LocalImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-! Infinitesimal thickenings. The reduction morphism is locally onto, and
its kernel is locally finitely generated and locally nilpotent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}


abbrev ringPart (π : R ⟶ A.R) (U : Opens X) : Coeff R U →+* Coeff A.R U :=
  (π.hom.app (op U)).hom

/-- On U, multiplication by a kills all products of n elements of the ideal,
also after passing to any smaller open. -/
def Kills (π : R ⟶ A.R) : ℕ → ∀ {U : Opens X}, Coeff R U → Prop
  | 0, _, a => a = 0
  | n+1, U, a => ∀ (W : Opens X) (i : W ≤ U) (b : Coeff R W),
    ringPart π W b = 0 → Kills π n (ρ R i a * b)

structure Thickening (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (A : Functions X) where
  π : R ⟶ A.R
  comm : ∀ {U : Opens X} (a b : Coeff R U), a*b = b*a
  onto : ∀ {U : Opens X} (a : Coeff A.R U) (p : X), p ∈ U →
    ∃ (W : Opens X) (i : W ≤ U), p ∈ W ∧ ∃ b, ringPart π W b = ρ A.R i a
  finite : ∀ p : X, ∃ (U : Opens X), p ∈ U ∧
    ∃ (J : Type) (_ : Fintype J) (a : J → Coeff R U),
      (∀ j, ringPart π U (a j) = 0) ∧
      ∀ {W : Opens X} (i : W ≤ U) (b : Coeff R W), ringPart π W b = 0 →
        ∀ x ∈ W, ∃ (T : Opens X) (k : T ≤ W), x ∈ T ∧ ∃ c : J → Coeff R T,
          (∑ j, c j * ρ R (k.trans i) (a j)) = ρ R k b
  nil : ∀ p : X, ∃ (U : Opens X), p ∈ U ∧ ∃ n, Kills π n (1 : Coeff R U)

namespace Thickening
variable (D : Thickening R A)

abbrev map (U : Opens X) := ringPart D.π U

theorem map_res (i : W ≤ U) (a : Coeff R U) :
    D.map W (ρ R i a) = ρ A.R i (D.map U a) :=
  congrArg (fun f : (R.obj.obj (op U) ⟶ A.R.obj.obj (op W)) => f a)
    (D.π.hom.naturality (homOfLE i).op)

theorem kills_res {n : ℕ} {a : Coeff R U} (h : Kills D.π n a) (i : W ≤ U) :
    Kills D.π n (ρ R i a) := by
  cases n with
  | zero => change a = 0 at h; rw [h,map_zero]; rfl
  | succ n =>
    intro T k b hb
    rw [Transfer.rr]
    exact h T (k.trans i) b hb

theorem rst_add (M : SheafOfModules.{0} R) (i : W ≤ U) (s t : Sec M U) :
    rst M i (s+t) = rst M i s + rst M i t := map_add _ _ _

def raw (M : SheafOfModules.{0} R) (U : Opens X) : Submodule (Coeff R U) (Sec M U) :=
  Submodule.span _ {s | ∃ b : Coeff R U, D.map U b = 0 ∧ ∃ t : Sec M U, b • t = s}

theorem raw_res {s : Sec M U} (h : s ∈ D.raw M U) (i : W ≤ U) :
    rst M i s ∈ D.raw M W := by
  induction h using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a,ha,t,rfl⟩ := hs
    rw [rst_smul]
    exact Submodule.subset_span ⟨_,by rw [D.map_res,ha,map_zero],_,rfl⟩
  | zero => rw [rst_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact (rst_add M i _ _).symm ▸ Submodule.add_mem _ h k
  | smul a s _ ih => rw [rst_smul]; exact Submodule.smul_mem _ _ ih

def member (s : Sec M U) : Prop :=
  ∀ x ∈ U, ∃ (W : Opens X) (i : W ≤ U), x ∈ W ∧ rst M i s ∈ D.raw M W

theorem restrict {s : Sec M U} (h : D.member s) (i : W ≤ U) :
    D.member (rst M i s) := by
  intro x hx
  obtain ⟨V,j,hv,hs⟩ := h x (i hx)
  refine ⟨V ⊓ W,inf_le_right,⟨hv,hx⟩,?_⟩
  simpa only [rst_rst] using D.raw_res hs (inf_le_left (b := W))

def ideal (M : SheafOfModules.{0} R) : M.Submodule where
  obj U := {
    carrier := {s | D.member s}
    zero_mem' := fun _ hx => ⟨_,le_rfl,hx,by rw [rst_zero]; exact Submodule.zero_mem _⟩
    add_mem' := by
      intro s t hs ht x hx
      obtain ⟨V,i,hv,h⟩ := hs x hx
      obtain ⟨W,j,hw,k⟩ := ht x hx
      refine ⟨V ⊓ W,inf_le_left.trans i,⟨hv,hw⟩,?_⟩
      rw [rst_add]
      apply Submodule.add_mem
      · simpa only [rst_rst] using D.raw_res h (inf_le_left (b := W))
      · simpa only [rst_rst] using D.raw_res k (inf_le_right (a := V))
    smul_mem' := by
      intro c s h x hx
      obtain ⟨W,i,hw,hs⟩ := h x hx
      exact ⟨W,i,hw,by rw [rst_smul]; exact Submodule.smul_mem _ _ hs⟩ }
  map := by intro U W j s hs; exact D.restrict hs j.unop.le
  isSheaf := by
    intro U s hs x hx
    obtain ⟨V,i,hi,hxV⟩ := hs x hx
    have hv : D.member (rst M i.le s) := hi
    obtain ⟨W,j,hxW,h⟩ := hv x hxV
    exact ⟨W,j.trans i.le,hxW,by simpa only [rst_rst] using h⟩

abbrev part (M : SheafOfModules.{0} R) := (D.ideal M).toSheafOfModules
abbrev inc (M : SheafOfModules.{0} R) : D.part M ⟶ M := (D.ideal M).ι
abbrev quotient (M : SheafOfModules.{0} R) := cokernel (D.inc M)
abbrev proj (M : SheafOfModules.{0} R) := cokernel.π (D.inc M)


end Oka.Stein.Thickening
