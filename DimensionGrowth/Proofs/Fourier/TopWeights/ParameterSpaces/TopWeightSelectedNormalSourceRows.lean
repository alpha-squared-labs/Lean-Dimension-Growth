/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightImmersedSourceRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedCellGenericOneRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedBaseChangeRows
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests

/-! The original compact rows on a decided chart, including its
nonreduced scheme structure and arbitrary presentations of the tower. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field K] [Fintype K]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) {S : B.Scheme} [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)
local notation "D" => selectedOrderDiagram r u C ι ψ et

include unit two odd in
/-- A normal affine chart deciding the prescribed tests gives every compact
row on the ambient nonreduced source when its inclusion is surjective and closed. -/
theorem selectedOrderRows_of_decidedNormalSourceOnSupport
    {X T : Scheme.{0}} [IsNoetherian X] [IsAffine T] [IsIntegral T] [IsNormal T]
    (j : T ⟶ X) [IsClosedImmersion j] [Surjective j] (a : X ⟶ Spec (.of A))
    (tests : ∀ U∈C.opens, (∀ t : T, (j ≫ a) t∈U) ∨ (∀ t : T, (j ≫ a) t∉U))
    (b : X ⟶ S.obj) [LocallyOfFiniteType b] [IsSeparated b] (J : CompactificationOf (Over.mk b))
    (E : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) (e : E ≅ (D) ⋙ pull a)
    (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (E.obj t)=0)
    (bound : (∀ x : X, a x ∈ C.support) → topologicalKrullDim (b.fiber (genericPoint S.obj)) ≤ 1) :
    denseCompactOrderRows ι ψ f b J E := by
  let R := (Γ(T,⊤) : Type)
  have : Nonempty (⊤ : T.Opens) := ⟨⟨Classical.choice (inferInstance : Nonempty T), trivial⟩⟩
  have : Nontrivial R := inferInstanceAs (Nontrivial Γ(T,⊤))
  let z := T.isoSpec.inv ≫ j
  have : IsClosedImmersion z := inferInstanceAs (IsClosedImmersion (T.isoSpec.inv ≫ j))
  have : Surjective z := inferInstanceAs (Surjective (T.isoSpec.inv ≫ j))
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp ‹IsLocallyNoetherian (Spec (.of R))›
  have : IsIntegral (Spec (.of R)) := isIntegral_of_isOpenImmersion T.isoSpec.inv
  have : IsNormal (Spec (.of R)) := isNormal_of_isOpenImmersion T.isoSpec.inv
  let raw : A →+* R := (Spec.preimage (z ≫ a)).hom
  let : Algebra k R := (raw.comp (algebraMap k A)).toAlgebra
  let φ : A →ₐ[k] R := { raw with commutes' := fun _ ↦ rfl }
  let v := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have square : v=z ≫ a := Spec.map_preimage _
  have twoR : IsUnit (2:R) := by simpa only [map_ofNat] using two.map φ
  have et' := (cover_finiteEtale (φ u) (unit.map φ) twoR).1
  have test (U) (hU : U∈C.opens) : (∀ y, v y∈U) ∨ (∀ y, v y∉U) := by
    rw [square]
    exact (tests U hU).imp (fun yes y ↦ yes (T.isoSpec.inv y)) (fun no y ↦ no (T.isoSpec.inv y))
  have : IsNoetherian (B.inclusion.obj S) := by
    have : IsLocallyNoetherian S.obj := LocallyOfFiniteType.isLocallyNoetherian f
    exact (⟨⟩ : IsNoetherian S.obj)
  let hR : B.Contains (Spec (.of R)) := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (z ≫ b) S.property
  let g : B.obj (Spec (.of R)) hR ⟶ S := ObjectProperty.homMk (z ≫ b)
  have : LocallyOfFiniteType (B.inclusion.map g) := inferInstanceAs (LocallyOfFiniteType (z ≫ b))
  have : IsSeparated (B.inclusion.map g) := inferInstanceAs (IsSeparated (z ≫ b))
  let L := J.restrictClosed z
  let x := geometricPointAt (Spec (.of R)) (genericPoint (Spec (.of R)))
  have chart : denseCompactOrderRows ι ψ f (z ≫ b) L ((D) ⋙ pull v) := by
    rcases selectedOrderDiagram_decidedTower φ.toRingHom φ.commutes r u (φ r) (φ u) rfl rfl et et' C ι ψ odd test with kept | dropped
    · have inside (x : X) : a x ∈ C.support := by
        obtain ⟨y,rfl⟩ := z.surjective x
        have mem : v y ∈ C.support := kept.1 y
        rwa [square] at mem
      have dim := (Fourier.dimension_over_open b (z ≫ b) z (𝟙 S.obj) (by simp)).trans (bound inside)
      exact selectedCell_genericOneOrderRows φ r u unit twoR et et' C ι ψ odd x B hR g L f test dim
    · refine ⟨⊤,isAffineOpen_top S.obj,Set.univ_nonempty,?_⟩
      intro ir y i
      apply zeroCharacterTower_realizable ι ψ isGeometricallyUnibranch_of_isNormal y ((⊤ : S.obj.Opens).ι ≫ f)
      intro t
      exact (pull (⊤ : S.obj.Opens).ι).map_isZero ((lowerShriekHomology (O) (z ≫ b) L i).map_isZero
        (((evaluation _ _).obj t).map_isZero dropped.2))
  obtain ⟨W,aff,ne,good⟩ := chart
  let iso : (E ⋙ pull z) ≅ (D) ⋙ pull v := Functor.isoWhiskerRight e (pull z) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (D) ((etaleModuleInverseImageCompIso (O) z a).symm ≪≫
      eqToIso (congrArg (etaleModuleInverseImage.{0,0} (O)) square.symm))
  refine ⟨W,aff,ne,?_⟩
  intro ir y i
  let recover := Functor.isoWhiskerRight iso.symm (lowerShriekHomology (O) (z ≫ b) L i) ≪≫
    restrictedCompactRow_thickeningIso z b J L E tors i
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (W.ι ≫ f)
    (Functor.isoWhiskerRight recover (pull W.ι)) (good y i).1 (good y i).2

include unit two odd in
/-- A normal affine chart deciding the prescribed tests gives every compact
row on the ambient nonreduced source when its inclusion is surjective and closed. -/
theorem selectedOrderRows_of_decidedNormalSource
    {X T : Scheme.{0}} [IsNoetherian X] [IsAffine T] [IsIntegral T] [IsNormal T]
    (j : T ⟶ X) [IsClosedImmersion j] [Surjective j] (a : X ⟶ Spec (.of A))
    (tests : ∀ U∈C.opens, (∀ t : T, (j ≫ a) t∈U) ∨ (∀ t : T, (j ≫ a) t∉U))
    (b : X ⟶ S.obj) [LocallyOfFiniteType b] [IsSeparated b] (J : CompactificationOf (Over.mk b))
    (E : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) (e : E ≅ (D) ⋙ pull a)
    (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (E.obj t)=0)
    (bound : topologicalKrullDim (b.fiber (genericPoint S.obj)) ≤ 1) :
    denseCompactOrderRows ι ψ f b J E :=
  selectedOrderRows_of_decidedNormalSourceOnSupport r u unit two et C ι ψ odd B f j a tests b J E e tors (fun _ ↦ bound)

end DimensionGrowth.Deligne
