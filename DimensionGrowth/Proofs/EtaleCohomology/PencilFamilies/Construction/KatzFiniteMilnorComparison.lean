/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Stacks 07KY for a tower of module complexes whose cohomology one degree
below the requested degree is finite. The conclusion uses the actual limit
projection furnished by its Milnor triangle. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TauCeti
namespace DimensionGrowth.Katz
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v
variable {R : Type} [CommRing R]

theorem finiteTower_milnorDifference_epi (T : ModuleTower.{v} R) (fin : ∀ m : ℕ, Finite (T.obj (op m))) :
    Epi (Pi.lift fun n : ℕ ↦ Pi.π (fun m : ℕ ↦ T.obj (op m)) n -
      Pi.π (fun m : ℕ ↦ T.obj (op m)) (n+1) ≫ T.map (homOfLE n.le_succ).op) := by
  let A (n : ℕ) := T.obj (op n)
  let e := ModuleCat.piIsoPi A
  let d := Pi.lift fun n : ℕ ↦ Pi.π A n - Pi.π A (n+1) ≫ T.map (homOfLE n.le_succ).op
  have ml := ModuleTower.isMittagLeffler_of_isArtinian T
  have surj := ModuleTower.shift_surjective_of_isMittagLeffler T ml
  have eq : e.inv ≫ d = ModuleCat.ofHom T.shift ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc,Category.assoc,Pi.lift_comp_π,Preadditive.comp_sub,← Category.assoc,
      ModuleCat.piIsoPi_inv_kernel_ι,ModuleCat.piIsoPi_inv_kernel_ι]
    ext x
    simp only [ModuleCat.hom_sub,LinearMap.sub_apply,ModuleCat.hom_comp,LinearMap.comp_apply,
      ModuleCat.hom_ofHom,LinearMap.proj_apply]
    dsimp only [A] at *
    change x n - _ = (T.shift x) n
    rw [ModuleTower.shift_apply,ModuleTower.transition_def]
  have : Epi (ModuleCat.ofHom T.shift) := (ModuleCat.epi_iff_surjective _).mpr surj
  have : Epi (e.inv ≫ d) := eq ▸ inferInstanceAs (Epi (ModuleCat.ofHom T.shift ≫ e.inv))
  exact epi_of_epi (e.inv) d

/-- Countable products of modules are exact, also when the modules live
in a larger universe than the ring. -/
theorem moduleCountableProducts_exact : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{v} R) := by
  have := (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).preservesFiniteColimits_of_preservesHomology
  exact HasExactLimitsOfShape.domain_of_functor (Discrete ℕ) (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

variable (D : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{v} R)) [HasProduct fun n : ℕ ↦ D.obj (op n)]
    (L : DerivedCategory (ModuleCat.{v} R))

/-- For a single structural map to the product, in every degree whose previous
cohomology groups are finite the actual Milnor projection is an isomorphism. -/
theorem finiteMilnor_homologyIso (limD : IsDerivedLimit D L) :
    ∃ a : L ⟶ ∏ᶜ fun n : ℕ ↦ D.obj (op n), ∀ r : ℤ,
      let H := DerivedCategory.homologyFunctor (ModuleCat.{v} R) r
      (∀ n : ℕ, Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (r-1)).obj (D.obj (op n)))) →
      ∃ e : H.obj L ≅ limit (D ⋙ H), ∀ n : ℕ,
        e.hom ≫ limit.π (D ⋙ H) (op n) = H.map (a ≫ Pi.π (fun n : ℕ ↦ D.obj (op n)) n) := by
  have := moduleCountableProducts_exact.{v} (R := R)
  obtain ⟨a,b,_,milnor⟩ := DerivedCategory.isDerivedLimit_homology_shortExact D L limD
  refine ⟨a,?_⟩
  intro r H fin
  obtain ⟨_,i,q,w,_,_,comm,short⟩ := milnor r
  let T := D ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) (r-1)
  have epi := finiteTower_milnorDifference_epi T fin
  have : Mono q := short.exact.mono_g ((Preadditive.epi_iff_isZero_cokernel _).mp epi |>.eq_of_src _ _)
  have : Epi q := short.epi_g
  have := isIso_of_mono_of_epi q
  exact ⟨asIso q,fun n ↦ (comm n).trans (H.map_comp _ _).symm⟩

end DimensionGrowth.Katz
