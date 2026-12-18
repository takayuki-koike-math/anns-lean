module

public import Oka.HyperSpectralPage

/-! The induced increasing filtration of the total term of a spectral object indexed by the extended integers. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper.Filtration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (X : Abelian.SpectralObject D EInt) (n : ℤ)
variable {i j k : EInt}

abbrev lo (i : EInt) : (⊥ : EInt) ⟶ i := homOfLE bot_le
abbrev hi (i : EInt) : i ⟶ (⊤ : EInt) := homOfLE le_top
abbrev all : (⊥ : EInt) ⟶ ⊤ := lo ⊤

abbrev total := (X.H n).obj (mk₁ all)

abbrev stage (i : EInt) := X.opcycles (lo i) (hi i) n

abbrev inc (i : EInt) : stage X n i ⟶ total X n :=
  X.fromOpcycles (lo i) (hi i) all (Subsingleton.elim ..) n

abbrev onto (i : EInt) : (X.H n).obj (mk₁ (lo i)) ⟶ stage X n i :=
  X.pOpcycles (lo i) (hi i) n

def rise (u : i ⟶ j) : stage X n i ⟶ stage X n j :=
  X.opcyclesMap (lo i) (hi i) (lo j) (hi j)
    (threeδ₂Toδ₁ (lo i) u (hi j) (lo j) (hi i)) n

@[reassoc (attr := simp)]
theorem rise_inc (u : i ⟶ j) : rise X n u ≫ inc X n j = inc X n i := by
  unfold rise inc
  rw [X.opcyclesMap_fromOpcycles _ _ _ _ all (Subsingleton.elim ..) all _ _ (𝟙 _) n,(X.H n).map_id,comp_id]

instance rise_mono (u : i ⟶ j) : Mono (rise X n u) :=
  mono_of_mono_fac (rise_inc X n u)

@[simp]
theorem rise_comp (u : i ⟶ j) (v : j ⟶ k) :
    rise X n u ≫ rise X n v = rise X n (u ≫ v) := by
  rw [← cancel_mono (inc X n k),assoc,rise_inc,rise_inc,rise_inc]

@[simp]
theorem rise_id : rise X n (𝟙 i) = 𝟙 _ := by
  rw [← cancel_mono (inc X n i),rise_inc,id_comp]

@[reassoc]
theorem onto_rise (u : i ⟶ j) :
    onto X n i ≫ rise X n u =
      (X.H n).map (twoδ₂Toδ₁ (lo i) u (lo j)) ≫ onto X n j := by
  apply X.p_opcyclesMap
end Oka.Grauert.Hyper.Filtration
