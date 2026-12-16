module

public import Oka.Exhaustion
public import Oka.SectionValues
public import Oka.LocalFamilies
public import Oka.SystemRelations
public import Oka.FirstCoherence

/-! Tuples of sections over the structure sheaf, and restriction of their linear combinations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}


abbrev OX (D : Opens V) := structureSheaf (E := V) D
abbrev Mod (D : Opens V) := SheafOfModules.{0} (OX D)
abbrev RingOn {D : Opens V} (U : Opens D) := Section (E := V) D univ U
abbrev Vec (M : Mod D) (I : Type) (U : Opens D) := I → ↥(Transfer.Sec M U)
abbrev Row (I : Type) (U : Opens D) := I → RingOn U
abbrev unit (D : Opens V) := SheafOfModules.unit (OX D)

variable {M : Mod D}

def rest (M : Mod D) (i : W ≤ U) : Vec M I U →+ Vec M I W where
  toFun s k := rst M i (s k)
  map_zero' := by funext k; exact rst_zero _ _
  map_add' s t := by funext k; exact map_add (M.val.map (homOfLE i).op).hom (s k) (t k)

abbrev res (i : W ≤ U) : RingOn U →+* RingOn W := ρ (OX D) i

def eval (x : U) : RingOn U →+* ℂ := sectionValue x

def lin {A T : Type} [CommRing A] [AddCommGroup T] [Module A T]
    [Fintype J] (g : J → T) (b : J → A) : T := ∑ j, b j • g j

def combine [Fintype J] (g : J → Vec M I U) : Row J U →ₗ[RingOn U] Vec M I U where
  toFun b := lin g b
  map_add' b c := by simp only [lin,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp only [lin,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul]

def cutRows (i : W ≤ U) (g : J → Vec M I U) : J → Vec M I W := fun j => rest M i (g j)

abbrev pull (i : W ≤ U) (b : Row J U) : Row J W := fun j => res i (b j)

omit [FiniteDimensional ℂ V]

@[simp] theorem rest_apply (i : W ≤ U) (s : Vec M I U) (k : I) :
    rest M i s k = rst M i (s k) := rfl

@[simp] theorem rest_rest (i : W ≤ U) (j : T ≤ W) (s : Vec M I U) :
    rest M j (rest M i s) = rest M (j.trans i) s :=
  funext (fun k => rst_rst M j i (s k))

@[simp] theorem rest_id (s : Vec M I U) : rest M le_rfl s = s :=
  funext (fun k => rst_id M (s k))

@[simp] theorem cut_cut (i : W ≤ U) (j : T ≤ W) (g : J → Vec M I U) :
    cutRows j (cutRows i g) = cutRows (j.trans i) g := funext (fun _ => rest_rest _ _ _)

@[simp] theorem cut_id (g : J → Vec M I U) : cutRows le_rfl g = g :=
  funext (fun _ => rest_id _)

@[simp] theorem res_res (i : W ≤ U) (j : T ≤ W) (s : RingOn U) :
    res j (res i s) = res (j.trans i) s := Transfer.rr (R := OX D) j i s

@[simp] theorem pull_pull (i : W ≤ U) (j : T ≤ W) (s : Row I U) :
    pull j (pull i s) = pull (j.trans i) s := funext fun _ => res_res i j _

@[simp] theorem pull_id (s : Row I U) : pull le_rfl s = s := funext fun _ => ρ_id (R := OX D) _

theorem rest_smul (i : W ≤ U) (c : RingOn U) (s : Vec M I U) :
    rest M i (c • s) = res i c • rest M i s := funext fun _ => rst_smul M i c _

variable [Fintype J]

theorem combine_apply (g : J → Vec M I U) (b : Row J U) (k : I) :
    combine g b k = ∑ j, b j • g j k := by
  change lin g b k = _
  simp only [lin,Finset.sum_apply,Pi.smul_apply]

theorem rest_combine (i : W ≤ U) (g : J → Vec M I U) (b : Row J U) :
    rest M i (combine g b) = combine (cutRows i g) (pull i b) := by
  change rest M i (lin g b) = lin (cutRows i g) (pull i b)
  simp only [lin,cutRows,pull,map_sum,rest_smul]

end Oka.Cartan.Sec
