/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumCoverTests
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePrimeToCovers
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseCohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion

/-! Connected covers of prime-to-ℓ degree suffice to test all local systems on a stratum. -/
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

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "F" => ZMod ℓ
local notation "D" R:arg f:arg => etaleModuleDirectImage.{0,0} R f
local notation "I" R:arg f:arg => etaleModuleInverseImage.{0,0} R f

/-- At any single degree q and for any morphism from a connected scheme to a Noetherian
scheme, the prime-field local-system test follows from the constant sheaf on connected
covers of degree prime to ℓ. The trace splits the inclusion on each such cover. -/
theorem lisseResidue_directImage_of_primeToCovers {W Y : Scheme.{0}} [ConnectedSpace W] [IsNoetherian Y]
    (j : W ⟶ Y) (q : ℕ)
    (cov : ∀ (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [ConnectedSpace S]
      (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      IsConstructibleEtaleModule (F) (((D (F) (v ≫ j)).rightDerived q).obj (unitSheaf (X := S) ℓ)))
    (L : EtaleModules.{0,0} (F) W) (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (F) W.smallEtaleTopology L) :
    IsConstructibleEtaleModule (F) (((D (F) j).rightDerived q).obj L) := by
  obtain ⟨S,v,d,fin,et,conn,rk,nd,Z,zero,last⟩ :=
    exists_connected_primeToEll_finiteEtale_relSeries_constantRankOneStep (Fact.out : ℓ.Prime) L loc
  obtain ⟨u,r,split⟩ := exists_comp_eq_id_directImage_inverseImage v d nd L
  let retr : Retract L ((D (F) v).obj ((I (F) v).obj L)) := ⟨u,r,split⟩
  let Q := IsConstructibleEtaleModule (X := Y) (F)
  have : Q.IsSerreClass := constructibleSerre (F) Y
  exact Q.prop_of_mono (retr.map ((D (F) j).rightDerived q)).i
    (Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (F) v j _ q)
      (constantFiltration_directImage_constructible ℓ (v ≫ j) q (cov S v d nd) _ Z zero last))

variable (k : Type) [Field k] (m : ℕ) {W : Scheme.{0}} [IsNoetherian W] [IsIntegral W] [IsNormal W]
  (j : W ⟶ Spec (.of (MvPolynomial (Fin m) k))) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
variable (a : ℕ)
local notation "Rₐ" => ZMod (ℓ^(a+1))

/-- On the original quasi-finite stratum, testing the rank-one mod-ℓ sheaf on connected
prime-to-ℓ covers in degrees 1 through b proves higher direct-image constructibility in
degrees zero through b for every finite local system at every positive ℓ-power precision. -/
theorem vectorStratum_higherDirectImages_of_primeToCovers (b : ℕ)
    (cov : ∀ (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [ConnectedSpace S]
      (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d → ∀ q : ℕ, 0 < q → q ≤ b →
      IsConstructibleEtaleModule (F) (((D (F) (v ≫ j)).rightDerived q).obj (unitSheaf (X := S) ℓ))) :
    ∀ (L : EtaleModules.{0,0} (Rₐ) W), Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Rₐ) W.smallEtaleTopology L →
      ∀ q : ℕ, q ≤ b → IsConstructibleEtaleModule (Rₐ) (((D (Rₐ) j).rightDerived q).obj L) := by
  apply vectorStratum_higherDirectImages_of_residueCovers k m j ℓ a b
  intro S v _ _ _ q pos qb
  let M := ModuleCat.of (F) (ULift.{1} (F))
  have fg : Module.Finite (F) M := Module.Finite.equiv (ULift.moduleEquiv (R := (F)) (M := (F))).symm
  let P := IsConstructibleEtaleModule (X := Spec (.of (MvPolynomial (Fin m) k))) (F)
  have : P.IsSerreClass := constructibleSerre (F) _
  let e := (D (F) v).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (F) v).app M)
  apply P.prop_of_iso ((finitePrefix_rightDerivedDirectImageIso (F) v j _ q ≪≫
    ((D (F) j).rightDerived q).mapIso e.symm).symm)
  exact lisseResidue_directImage_of_primeToCovers ℓ j q (fun T w _ _ _ d _ nd ↦ cov T w d nd q pos qb) _
    (isFiniteTypeLocallyConstant_directImage_inverseImage (F) v _
      (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg))
end DimensionGrowth.Fourier
