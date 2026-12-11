/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicCoefficientExact
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
import StacksFrontier.Homology.DerivedIndexing.Basic
import TauCeti.CategoryTheory.Sites.Limits

/-! Dévissage of the original higher direct images in Katz, Corollary 14.
The five-term piece of the long exact sequence is needed because finite
locally constant sheaves form a weak Serre class. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz
open EtaleSpecialization EtaleCompactSections
open scoped ZeroObject
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem deltaFunctor_middle {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (H : DeltaFunctor A B) (P : ObjectProperty B) [P.IsWeakSerreClass]
    {S : ShortComplex A} (hs : S.ShortExact) (left : ∀ i, P ((H.functor i).obj S.X₁))
    (right : ∀ i, P ((H.functor i).obj S.X₃)) (i : ℕ) : P ((H.functor i).obj S.X₂) := by
  cases i with
  | zero =>
    let z : (0 : B) ⟶ (H.functor 0).obj S.X₁ := 0
    have hz : z ≫ (H.functor 0).map S.f = 0 := zero_comp
    exact ObjectProperty.prop_mid_of_exact₄ P.prop_obj₂_of_exact hz ((S.map (H.functor 0)).zero) (H.map_g_δ hs 0)
      (((ShortComplex.mk _ _ hz).exact_iff_mono rfl).2 (H.mono_map_f hs)) (H.exact_map hs 0) (H.exact_δ₁ hs 0)
      P.prop_zero (left 0) (right 0) (left 1)
  | succ n =>
    exact ObjectProperty.prop_mid_of_exact₄ P.prop_obj₂_of_exact (H.δ_map_f hs n) ((S.map (H.functor (n+1))).zero)
      (H.map_g_δ hs (n+1)) (H.exact_δ₂ hs n) (H.exact_map hs (n+1)) (H.exact_δ₁ hs (n+1))
      (right n) (left (n+1)) (right (n+1)) (left (n+2))

/-- On the unmodified ℤℓ-module tower, membership of every higher direct
image in a weak Serre class need only be tested at the residue level. -/
theorem directImageTower_of_residue (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (P : ObjectProperty (Sheaf Y.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))) [P.IsWeakSerreClass]
    (residue : ∀ i, P ((directImageTower ℓ f i).obj (op 0))) :
    ∀ n i, P ((directImageTower ℓ f i).obj (op n)) := by
  let push := (etaleBaseChange f).sheafPushforwardContinuous (ModuleCat.{0} ℤ_[ℓ]) Y.smallEtaleTopology X.smallEtaleTopology
  let H := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives push
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])
  have : PreservesFiniteLimits C := inferInstanceAs (PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])))
  have : C.Additive := Functor.additive_of_preserves_binary_products _
  intro n
  induction n with
  | zero => exact residue
  | succ n ih =>
    obtain ⟨u,zero,ex⟩ := coefficientTower_shortExact ℓ n
    exact deltaFunctor_middle H P (ex.map_of_exact C) residue ih

/-- Vanishing in a single degree at the residue level propagates to the
same degree at every precision, without conditions on adjacent degrees. -/
theorem directImageTower_zero_of_residue (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (i : ℕ) (h : IsZero ((directImageTower ℓ f i).obj (op 0))) :
    ∀ n, IsZero ((directImageTower ℓ f i).obj (op n)) := by
  let G := (etaleBaseChange f).sheafPushforwardContinuous (ModuleCat.{0} ℤ_[ℓ]) Y.smallEtaleTopology X.smallEtaleTopology
  let H := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])
  have : C.Additive := Functor.additive_of_preserves_binary_products _
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,_,ex⟩ := coefficientTower_shortExact ℓ n
    exact (H.exact_map (ex.map_of_exact C) i).isZero_of_both_isZero h ih

end DimensionGrowth.Katz
