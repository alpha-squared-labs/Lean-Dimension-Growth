/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFieldMember
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilFixedSection
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzSingularHyperplaneCut
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

/-! Katz, Lemma 12 (p. 885). The fixed hyperplane section on any field-valued fibre. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  (A : X.Modules) [IsInvertibleModule X A] (m : ℕ) (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1+m), ⊤))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
local notation "p" => pullback.fst f (π)
local notation "J" => intrinsicSectionIdeal (natTensorPow A 1) (globalSection X _ L)
local notation "I₀" => intrinsicSectionIdeal (natTensorPow A (1+m)) H

/-- On every test scheme mapping into the hyperplane, the universal member
has exactly the same ideal as the pullback of H. -/
theorem intrinsicTotalIdeal_on_hyperplane {V : Scheme.{0}} (u : V ⟶ pullback f (π))
    (hL : pullbackGlobalSections (u ≫ (p)) (natTensorPow A 1) (globalSection X _ L) = 0) :
    (intrinsicTotalIdeal f A m L G H).comap u = (I₀).comap (u ≫ (p)) := by
  let D := natTensorPow A (1+m)
  have hD : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D :=
    isInvertibleModule_natTensorPow A _
  let v := globalSection X D (mul L G)
  have hv := (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff u (p) D v).mp
    (pullback_product_vanishes_of_left (u ≫ (p)) A m L G hL)
  change (zeroScheme _ _ (pencilProductSection f D H v)).comap u = (zeroScheme X D H).comap _
  rw [← Stacks.Divisors.zeroScheme_pullback, pencilProductSection, pullbackGlobalSections_sub_smul,
    hv, smul_zero, sub_zero, Stacks.Divisors.zeroScheme_pullback,
    Stacks.Divisors.zeroScheme_pullback, Scheme.IdealSheafData.comap_comp]

variable {K : Type} [Field K] [Algebra k K] (t : K)
local notation "eK" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "a" => pullback.fst f (eK)
local notation "Jk" => (J).comap (a)
local notation "Ik" => intrinsicSectionIdeal (natTensorPow ((Scheme.Modules.pullback (a)).obj A) (1+m))
  ((pencilFieldMember f A m L G H t).eval (op ⊤))

/-- On a field-valued fibre the complete hyperplane section is isomorphic to
the fixed pair of equations on the base-changed ambient scheme. -/
def pencilFieldMember_fixedSectionIso :
    ((Jk).comap (Ik).subschemeι).subscheme ≅ (((I₀).comap (a)).comap (Jk).subschemeι).subscheme := by
  let i := (Jk).subschemeι
  let g := pencilFieldGraph f t
  have hg : g ≫ (p) = (a) := pullback.lift_fst ..
  have hL : pullbackGlobalSections (i ≫ (a)) _ (globalSection X _ L) = 0 := by
    let M := natTensorPow A 1
    have inv : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
      isInvertibleModule_natTensorPow A 1
    apply (@pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M inv (globalSection X M L) _ _).mpr
    exact ⟨Scheme.IdealSheafData.subschemeMap (Jk) (J) (a) ((J).le_map_comap (a)),
      Scheme.IdealSheafData.subschemeMap_subschemeι (Jk) (J) (a) ((J).le_map_comap (a))⟩
  have eq : (Ik).comap i = ((I₀).comap (a)).comap i := by
    apply (congrArg (fun T : (pullback f (eK) : Scheme).IdealSheafData => T.comap i) (pencilFieldMember_ideal f A m L G H t).symm).trans
    change ((intrinsicTotalIdeal f A m L G H).comap g).comap i = _
    rw [← Scheme.IdealSheafData.comap_comp,
      intrinsicTotalIdeal_on_hyperplane f A m L G H (i ≫ g) (by rwa [Category.assoc, hg]),
      Category.assoc, hg, Scheme.IdealSheafData.comap_comp]
  exact (Jk).comapIso (Ik).subschemeι ≪≫ pullbackSymmetry (Ik).subschemeι i ≪≫
    ((Ik).comapIso i).symm ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme eq)

end DimensionGrowth.Katz
