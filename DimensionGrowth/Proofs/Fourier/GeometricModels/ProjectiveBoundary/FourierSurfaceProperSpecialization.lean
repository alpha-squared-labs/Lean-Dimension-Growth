/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedFibreComparison
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveCompactificationBound
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleAlgClosedExtension

/-! Specialization of proper finite étale covers and cohomological bounds for surfaces. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Specialization of proper finite étale covers gives the covering hypothesis
on a fibre product with the closed fibre, including models finite over the
original proper scheme. -/
theorem fourierClosedFibre_modelLifting_of_properSpecialization
    (spec : ProperHenselianFiniteEtaleEquivalence.{0}) (R : Type) [CommRing R] [HenselianLocalRing R]
    {X T : Scheme.{0}} (π : X ⟶ Spec (.of R)) [IsProper π] (f : T ⟶ X) [IsProper f] :
    (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion R π))).EssSurj := by
  change (finiteEtaleBaseChange (pullback.fst f (pullback.fst π (residueFieldPoint R)))).EssSurj
  rw [← pullbackRightPullbackFstIso_hom_fst π (residueFieldPoint R) f]
  apply essSurj_finiteEtaleBaseChange_comp_of_isIso
  exact (spec R (f ≫ π) inferInstance).essSurj

attribute [local instance] geometricGerm_henselian

/-- The binary plane vanishing needed in the affine induction follows
from specialization of finite étale covers on proper schemes. -/
theorem fourierPlane_binaryBound_of_properSpecialization
    (spec : ProperHenselianFiniteEtaleEquivalence.{0}) (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 := by
  apply fourierAffinePlane_binaryBound_of_closedCoverLifting
  intro W u _ _ z _ T f _ _
  exact fourierClosedFibre_modelLifting_of_properSpecialization spec _ _ f

/-- Over a separably closed field of characteristic different from two,
all affine schemes of finite type and dimension at most two satisfy the
binary-power bound, given proper specialization of finite étale covers. -/
theorem fourierAffineSurface_binaryPowerBound_of_properSpecialization
    (spec : ProperHenselianFiniteEtaleEquivalence.{0}) {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {S : Scheme.{0}} [IsAffine S] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim S ≤ 2) (a : ℕ) : FourierAnnihilatorBound S (2^a) 2 := by
  let L := AlgebraicClosure k
  let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : UniversalHomeomorphism (pullback.fst p g) :=
    ⟨MorphismProperty.pullback_fst p g (universalHomeomorphism_specMap_algebraMap k L).universally_isHomeomorph⟩
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k L)).mpr (NeZero.ne (2 : k))⟩
  have : IsAffineHom p := inferInstance
  have : IsAffine (pullback p g) := isAffine_of_isAffineHom (pullback.snd p g)
  have eq := IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_pullbackFst_specMap_algebraMap k L p)
  apply FourierAnnihilatorBound.of_universalHomeomorphism (pullback.fst p g)
  exact fourierAffineAnnihilatorBound_of_oneSpace (2^a) 2 ((fourierPlane_binaryBound_of_properSpecialization spec L).pow a)
    (pullback.snd p g) (eq.le.trans dim)

/-- The same specialization input gives the ordinary bound four on
quasi-compact quasi-separated surfaces, via the Zariski topology. -/
theorem fourierSurface_binaryPowerBound_of_properSpecialization
    (spec : ProperHenselianFiniteEtaleEquivalence.{0}) {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim X ≤ 2) (a : ℕ) :
    FourierAnnihilatorBound X (2^a) 4 := by
  apply FourierAnnihilatorBound.of_affineOpens (2^a) 2 2 dim
  intro U aff
  have : IsAffine U.toScheme := aff
  exact fourierAffineSurface_binaryPowerBound_of_properSpecialization spec (U.ι ≫ p)
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) a

/-- On a proper compactification of dimension at most two the resulting
compactly supported groups vanish in all degrees above four. -/
theorem fourierSurface_compactVanishing_of_properSpecialization
    (spec : ProperHenselianFiniteEtaleEquivalence.{0}) {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {X U : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim X ≤ 2)
    (j : U ⟶ X) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (q : ℕ) (high : 4 < q) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj F) q) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
  have : J.Additive := inferInstanceAs (Stacks.EtaleCohomology.extensionByZero.{0,0} j).Additive
  exact fourierSurface_binaryPowerBound_of_properSpecialization spec p dim a
    (J.obj F) (coefficientAnnihilator_map J ann) q high

end DimensionGrowth
