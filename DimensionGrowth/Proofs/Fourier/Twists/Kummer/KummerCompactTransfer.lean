/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomTensor

/-! Tensor the sign inclusion and transfer with the actual phase coefficient
and take compact cohomology. At powers of two the composite remains twice
the identity. Over a characteristic-zero coefficient field it splits. -/

@[expose] public noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
namespace DimensionGrowth.KummerSign
open EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Λ : Type} [CommRing Λ]
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{0} Λ

/-- Tensor the coefficient presheaves sectionwise and sheafify. -/
def tensorCoefficient (G : Sheaf J M) : Sheaf J M ⥤ Sheaf J M :=
  sheafToPresheaf J M ⋙ tensorLeft G.obj ⋙ presheafToSheaf J M

private theorem tensorLeft_additive (G : Sheaf J M) : (tensorLeft G.obj).Additive where
  map_add {Y Z} f g := by
    apply NatTrans.ext
    funext U
    change G.obj.obj U ◁ (f.app U + g.app U) = G.obj.obj U ◁ f.app U + G.obj.obj U ◁ g.app U
    exact MonoidalPreadditive.whiskerLeft_add _ _

instance (G : Sheaf J M) : (tensorCoefficient G).Additive := by
  let := tensorLeft_additive G
  unfold tensorCoefficient
  infer_instance

variable {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
variable {S : Scheme.{0}} (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]
variable (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} Λ)) (i : ℕ)

abbrev phaseCompactFunctor (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} Λ)) (i : ℕ) : Sheaf (Scheme.smallEtaleTopology (Spec (.of A))) (ModuleCat.{0} Λ) ⥤ AddCommGrpCat.{0} :=
  tensorCoefficient G ⋙ extensionByZero j Λ ⋙
    sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat Λ) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} S.smallEtaleTopology i

/-- In every degree and at every finite precision, the kernel of the map
from the sign cohomology to permutation cohomology is annihilated by two. -/
theorem compactTransfer_composite :
    (phaseCompactFunctor j G i).map (inclusion u et Λ) ≫
      (phaseCompactFunctor j G i).map (transfer u et Λ) = 𝟙 ((phaseCompactFunctor j G i).obj (signSheaf u et Λ)) + 𝟙 _ := by
  let : (extensionByZero j Λ).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
  let : PreservesBinaryBiproducts (extensionByZero j Λ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : (extensionByZero j Λ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let C := phaseCompactFunctor j G i
  have : C.Additive := inferInstanceAs (phaseCompactFunctor j G i).Additive
  change C.map _ ≫ C.map _ = _
  rw [← C.map_comp, inclusion_transfer, C.map_add, C.map_id]

theorem compactInclusion_kernel_two
    (x : (phaseCompactFunctor j G i).obj (signSheaf u et Λ))
    (zero : (phaseCompactFunctor j G i).map (inclusion u et Λ) x = 0) : x + x = 0 := by
  have h := ConcreteCategory.congr_hom (compactTransfer_composite u et j G i) x
  change (phaseCompactFunctor j G i).map (transfer u et Λ)
    ((phaseCompactFunctor j G i).map (inclusion u et Λ) x) = x+x at h
  rw [zero,map_zero] at h
  exact h.symm

end DimensionGrowth.KummerSign
