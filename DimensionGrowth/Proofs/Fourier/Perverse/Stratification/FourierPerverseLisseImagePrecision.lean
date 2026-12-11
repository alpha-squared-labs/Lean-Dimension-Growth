/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothImageDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Ordinary direct images of finite local systems at all positive ℓ-power
precisions from residue local systems through the same degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime] (a : ℕ)
local notation "F" => ZMod ℓ
local notation "Rₐ" => ZMod (ℓ^(a+1))
local notation "D" R':arg f:arg => etaleModuleDirectImage.{0,0} R' f

/-- On an integral normal source, constructibility through q for residue
local systems implies it in degree q for all finite ℓ-power local systems.
A finite étale trivialization can have degree divisible by ℓ. -/
theorem lisseImage_primePower_of_residueLisse {X Y : Scheme.{0}} [IsIntegral X] [IsNormal X]
    [IsNoetherian Y] (f : X ⟶ Y) (q : ℕ)
    (res : ∀ r ≤ q, ∀ L : EtaleModules.{0,0} (F) X,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (F) X.smallEtaleTopology L →
      IsConstructibleEtaleModule (F) (((D (F) f).rightDerived r).obj L))
    (L : EtaleModules.{0,0} (Rₐ) X)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Rₐ) X.smallEtaleTopology L) :
    IsConstructibleEtaleModule (Rₐ) (((D (Rₐ) f).rightDerived q).obj L) := by
  let Q := IsConstructibleEtaleModule (X := Y) (Rₐ)
  have : Q.IsSerreClass := constructibleSerre (Rₐ) Y
  have embed (N : EtaleModules.{0,0} (Rₐ) X)
      (ln : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Rₐ) X.smallEtaleTopology N) :
      ∃ (G : EtaleModules.{0,0} (Rₐ) X) (u : N ⟶ G), Mono u ∧
        Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Rₐ) X.smallEtaleTopology (cokernel u) ∧
        ∀ r ≤ q, Q (((D (Rₐ) f).rightDerived r).obj G) := by
    obtain ⟨T,ft,nt,M,fg,⟨triv⟩⟩ := exists_finiteEtale_trivialization
      (isGeometricallyUnibranch_of_isNormal (X := X)) ln
    let v : T.left ⟶ X := T.hom
    have : IsFinite v := ft
    have : Etale v := T.prop
    have : UniversallyOpen v := UniversallyOpen.of_flat v
    have : Surjective v := ⟨by rw [← Set.range_eq_univ]
                               exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩
                                 (Set.range_nonempty _)⟩
    let u := (etaleModuleInverseImageAdj.{0,0} (Rₐ) v).unit.app N
    have : Mono u := mono_etaleModuleInverseImageAdj_unit_app (Rₐ) v N
    let B := ModuleCat.of (F) (ULift.{1} (F))
    have fb : Module.Finite (F) B := Module.Finite.equiv (ULift.moduleEquiv (R := (F)) (M := (F))).symm
    let e := (D (Rₐ) v).mapIso (etaleModuleInverseImageIsoConstantOfOverPullback T (Rₐ) N M triv)
    refine ⟨_,u,inferInstance,?_,?_⟩
    · exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (Rₐ) u ln
        (isFiniteTypeLocallyConstant_directImage_inverseImage (Rₐ) v N ln)
    · intro i le
      apply Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (Rₐ) v f _ i ≪≫ ((D (Rₐ) f).rightDerived i).mapIso e.symm)
      apply rightDerived_constant_primePower_of_residue ℓ a (v ≫ f) i _ M fg
      let e₀ := (D (F) v).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (F) v).app B)
      apply (IsConstructibleEtaleModule (F)).prop_of_iso
        ((finitePrefix_rightDerivedDirectImageIso (F) v f _ i ≪≫ ((D (F) f).rightDerived i).mapIso e₀.symm).symm)
      exact res i le _ (isFiniteTypeLocallyConstant_directImage_inverseImage (F) v _
        (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ B fb))
  suffices go : ∀ r ≤ q, ∀ N : EtaleModules.{0,0} (Rₐ) X,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Rₐ) X.smallEtaleTopology N →
      Q (((D (Rₐ) f).rightDerived r).obj N) from go q le_rfl L loc
  intro r
  induction r with
  | zero =>
    intro bound N ln
    obtain ⟨G,u,_,_,fin⟩ := embed N ln
    apply Q.prop_of_iso ((D (Rₐ) f).rightDerivedZeroIsoSelf.app N).symm
    exact Q.prop_of_mono ((D (Rₐ) f).map u)
      (Q.prop_of_iso ((D (Rₐ) f).rightDerivedZeroIsoSelf.app G) (fin 0 bound))
  | succ r ih =>
    intro bound N ln
    obtain ⟨G,u,_,lc,fin⟩ := embed N ln
    let K := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
    have ex : K.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
    let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D (Rₐ) f)
    exact Q.prop_X₂_of_exact (δ.exact_δ₂ ex r) (ih (by omega) _ lc) (fin _ bound)

end DimensionGrowth.Fourier
