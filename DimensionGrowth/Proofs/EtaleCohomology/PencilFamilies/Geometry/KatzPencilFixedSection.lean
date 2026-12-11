/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilFamily
import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

/-! The scheme-theoretic hyperplane cut of every pencil member, Katz, Lemmas 9 and 12. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (g : Y ⟶ X) (A : X.Modules) [IsInvertibleModule X A]
  (m : ℕ) (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))
/-- A pullback killing the linear factor kills the product in the graded section ring. -/
theorem pullback_product_vanishes_of_left (h : pullbackGlobalSections g _ (globalSection X _ L) = 0) :
    pullbackGlobalSections g _ (globalSection X _ (mul L G)) = 0 := by
  rw [← mul_comm' G L, globalSection_comp, pullbackGlobalSections_naturality, globalSection_mul,
    pullbackGlobalSections_naturality, h, map_zero, map_zero]

/-- Restricted to the scheme cut out by L, the ideal of H − tLG equals the ideal of H. -/
theorem fixedHyperplane_member_ideal :
    let J := @zeroScheme X (natTensorPow A 1) (isInvertibleModule_natTensorPow A 1) (globalSection X _ L)
    let I := @zeroScheme X (natTensorPow A (1+m)) (isInvertibleModule_natTensorPow A _) ((intrinsicPencilMember A m L G H t).eval (op ⊤))
    let I₀ := @zeroScheme X (natTensorPow A (1+m)) (isInvertibleModule_natTensorPow A _) H
    I.comap J.subschemeι = I₀.comap J.subschemeι := by
  intro J I I₀
  let D := natTensorPow A (1+m)
  have hD : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D := isInvertibleModule_natTensorPow A _
  let D₁ := natTensorPow A 1
  have hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D₁ := isInvertibleModule_natTensorPow A 1
  have h0 : pullbackGlobalSections J.subschemeι _ (globalSection X _ L) = 0 :=
    (@pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X D₁ hL (globalSection X _ L) _ J.subschemeι).2 ⟨𝟙 _, Category.id_comp _⟩
  change (zeroScheme X D _).comap _ = (zeroScheme X D H).comap _
  rw [← Stacks.Divisors.zeroScheme_pullback, ← Stacks.Divisors.zeroScheme_pullback,
    intrinsicPencilMember_eval, pullbackGlobalSections_sub_smul, pullback_product_vanishes_of_left J.subschemeι A m L G h0, smul_zero, sub_zero]
/-- Inside the actual member, the scheme cut by the pulled-back hyperplane
is isomorphic to the fixed scheme H = L = 0, including its nilpotent structure. -/
def intrinsicMember_fixedSectionIso :
    let J := @zeroScheme X (natTensorPow A 1) (isInvertibleModule_natTensorPow A 1) (globalSection X _ L)
    let I := @zeroScheme X (natTensorPow A (1+m)) (isInvertibleModule_natTensorPow A _) ((intrinsicPencilMember A m L G H t).eval (op ⊤))
    let I₀ := @zeroScheme X (natTensorPow A (1+m)) (isInvertibleModule_natTensorPow A _) H
    (J.comap I.subschemeι).subscheme ≅ (I₀.comap J.subschemeι).subscheme := by
  intro J I I₀
  exact J.comapIso I.subschemeι ≪≫ pullbackSymmetry I.subschemeι J.subschemeι ≪≫
    (I.comapIso J.subschemeι).symm ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme (fixedHyperplane_member_ideal A m L G H t))

end DimensionGrowth.Katz
