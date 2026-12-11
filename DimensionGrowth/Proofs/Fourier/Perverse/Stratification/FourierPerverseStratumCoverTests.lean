/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteDirect
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseResidueFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Reduction of finitely many higher direct-image tests on a stratum to the
constant residue sheaf on finite étale covers of that stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
variable {W : Scheme.{0}} [IsNoetherian W] [IsIntegral W] [IsNormal W]
  (j : W ⟶ Spec (.of (MvPolynomial (Fin m) k))) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
local notation "D" R:arg f:arg => etaleModuleDirectImage.{0,0} R f
local notation "C₀" R:arg X:arg => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{1} R)

/-- For a normal integral quasi-finite stratum over affine space, constructibility of all
direct images through b of finite local systems is equivalent to testing finite constant
modules on its finite étale covers in positive degrees through b. -/
theorem vectorStratum_higherDirectImages_iff_finiteCovers (b : ℕ) :
    (∀ (L : EtaleModules.{0,0} Λ W), Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology L →
      ∀ q : ℕ, q ≤ b → IsConstructibleEtaleModule Λ (((D Λ j).rightDerived q).obj L)) ↔
    (∀ (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [Surjective v] (M : ModuleCat.{1} Λ), Module.Finite Λ M →
      ∀ q : ℕ, 0 < q → q ≤ b → IsConstructibleEtaleModule Λ (((D Λ (v ≫ j)).rightDerived q).obj ((C₀ Λ S).obj M))) := by
  let Q := IsConstructibleEtaleModule (X := (V)) Λ
  have : Q.IsSerreClass := constructibleSerre Λ (V)
  constructor
  · intro fin S v _ _ _ M fg q _ qb
    let L := (C₀ Λ W).obj M
    have lc := isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L
      (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
    let e := (D Λ v).mapIso ((etaleModuleInverseImageConstantIso.{0,0} Λ v).app M)
    exact Q.prop_of_iso ((finitePrefix_rightDerivedDirectImageIso Λ v j _ q ≪≫
      ((D Λ j).rightDerived q).mapIso e.symm).symm) (fin _ lc q qb)
  · intro cov L ls q qb
    induction q generalizing L with
    | zero =>
      exact Q.prop_of_iso ((D Λ j).rightDerivedZeroIsoSelf.app L).symm
        (vectorStratum_lisseDirectImage_constructible k m Λ j L ls)
    | succ q ih =>
      obtain ⟨T,ft,nt,M,fg,⟨triv⟩⟩ := exists_finiteEtale_trivialization
        (isGeometricallyUnibranch_of_isNormal (X := W)) ls
      let v : T.left ⟶ W := T.hom
      have : IsFinite v := ft
      have : Etale v := T.prop
      have : Surjective v := ⟨by rw [← Set.range_eq_univ]
                                 exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩
                                   (Set.range_nonempty _)⟩
      let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app L
      have : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v L
      let S := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
      have ex : S.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩
      have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ Λ u ls
        (isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L ls)
      let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D Λ j)
      apply Q.prop_X₂_of_exact (E.exact_δ₂ ex q)
      · exact ih _ lc (by omega)
      · let e := (D Λ v).mapIso (etaleModuleInverseImageIsoConstantOfOverPullback T Λ L M triv)
        exact Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso Λ v j _ (q+1) ≪≫
          ((D Λ j).rightDerived (q+1)).mapIso e.symm) (cov T.left v M fg _ (Nat.succ_pos _) qb)

variable (ℓ a : ℕ) [Fact ℓ.Prime]
local notation "R" => ZMod (ℓ^(a+1))
local notation "F" => ZMod ℓ

/-- Testing the single rank-one mod-ℓ constant sheaf on finite étale covers suffices for all
finite local systems over every positive ℓ-power precision, throughout the same degree range. -/
theorem vectorStratum_higherDirectImages_of_residueCovers (b : ℕ)
    (cov : ∀ (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [Surjective v],
      ∀ q : ℕ, 0 < q → q ≤ b → IsConstructibleEtaleModule (F)
        (((D (F) (v ≫ j)).rightDerived q).obj (unitSheaf (X := S) ℓ))) :
    ∀ (L : EtaleModules.{0,0} (R) W), Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) W.smallEtaleTopology L →
      ∀ q : ℕ, q ≤ b → IsConstructibleEtaleModule (R) (((D (R) j).rightDerived q).obj L) := by
  apply (vectorStratum_higherDirectImages_iff_finiteCovers k m (R) j b).mpr
  intro S v _ _ _ M fg q pos le
  exact rightDerived_constant_primePower_of_residue ℓ a (v ≫ j) q (cov S v q pos le) M fg
end DimensionGrowth.Fourier
