/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierAdicUniversalStrata
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.NagataConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekLevelIsogeny

/-! Positive compact direct images on a quasi-finite parameter chart.
A finite compactification computes the original sheaf in any choice of
compactification. This applies to the actual signed tower in every precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf CategoryTheory.LAdicTower
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For a separated quasi-finite family of finite presentation, every
positive compact direct image of a sheaf killed by a fixed nonzero
integer vanishes on the entire parameter scheme. -/
theorem quasiFinite_lowerShriekHomology_isZero {X Y : Scheme.{0}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (Λ : Type) [CommRing Λ] (F : EtaleModules.{0,0} Λ X)
    (m : ℕ) (hm : 0 < m) (kill : m • 𝟙 F = 0) (q : ℕ) (pos : 0 < q) :
    IsZero ((lowerShriekHomology Λ f j (q:ℤ)).obj F) := by
  obtain ⟨T,a,π,oa,_,fin,_,eq⟩ := Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_finitePresentation_factorization f
  let jc : CompactificationOf (Over.mk f) :=
    ⟨StructuredArrow.mk (Y := Over.mk π) (Over.homMk a eq.symm),⟨oa,inferInstanceAs (IsProper π)⟩⟩
  have : IsFinite jc.toBase := fin
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let K := S.obj F
  have hk : m • 𝟙 K = 0 := by
    change m • 𝟙 (S.obj F) = 0
    rw [←S.map_id,←S.map_nsmul,kill,S.map_zero]
  let change := (derivedLowerShriekCompactificationIso f j jc Λ).app
    ⟨K,isTorsionPlus_of_nsmul_id_eq_zero K m hm hk⟩
  obtain ⟨compute⟩ := nonempty_rightDerived_iso_homology_derivedLowerShriek_singleFunctor f jc Λ F q
  exact IsZero.of_iso (isZero_rightDerived_etaleModuleDirectImage_of_isIntegralHom Λ jc.toBase _ q pos)
    (lowerShriekHomologyIsoHomologyDerivedLowerShriek Λ f j F q ≪≫
      (DerivedCategory.Plus.homologyFunctor _ _).mapIso change ≪≫ compute.symm)

section Adic
variable (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
  (f : X ⟶ Y) [sF : IsSeparated (B.inclusion.map f)] [qF : LocallyQuasiFinite (B.inclusion.map f)]
  [pF : LocallyOfFinitePresentation (B.inclusion.map f)] [cF : QuasiCompact (B.inclusion.map f)]
  (j : CompactificationOf (Over.mk (B.inclusion.map f))) (G : LAdicSheaf.{0,1} B X 2)
local notation "ad₂" => signedAdicGenericAdjoint B
local notation "ov₂" => signedAdicGenericOverSheafify B
local notation "sh₂" => signedAdicGenericSheafify B
attribute [local instance] signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
include sF qF pF cF
local notation "tower" => LAdicSheaf.lowerShriekTower B 2 f j G
local notation "im₂" => LAdicSheaf.higherDirectImageShriek B 2 f j G

/-- The actual levelwise compact direct image of the flat integral
model vanishes in all positive degrees at every precision. -/
theorem quasiFinite_adicShriekTower_isZero (q : ℕ) (pos : 0 < q) (n : ℕ) :
    IsZero (((tower) q).obj (op n)) := by
  have hn : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
  let : CompactSpace (B.inclusion.obj Y) := hn.toCompactSpace
  let : QuasiSeparatedSpace (B.inclusion.obj Y) := @IsLocallyNoetherian.quasiSeparatedSpace _ hn.toIsLocallyNoetherian
  let D := LAdicSheaf.flatModel B 2 G
  exact quasiFinite_lowerShriekHomology_isZero (B.inclusion.map f) j ℤ_[2] _ (2^(n+1)) (by positivity)
    (LAdicSheaf.pow_nsmul_id_padicTower_obj B 2 D n) q pos

/-- Lissity of every positive ordinary adic compact image on this chart,
for all precisions at once. -/
theorem quasiFinite_adicShriek_isLisse (q : ℕ) (pos : 0 < q) : ((im₂) q).IsLisse := by
  apply LAdicSheaf.isLisse_higherDirectImageShriek B 2 f j G q
  intro n
  exact isFiniteTypeLocallyConstant_congr _ ℤ_[2]
    (quasiFinite_adicShriekTower_isZero B f j G q pos n).isoZero.symm
    (isFiniteTypeLocallyConstant_zero _ ℤ_[2])


/-- The levels of the output adic sheaf itself vanish, including the
stable image used to construct the ordinary adic direct image. -/
theorem quasiFinite_adicShriek_padicLevel_isZero (q : ℕ) (pos : 0 < q) (n : ℕ) :
    IsZero ((LAdicSheaf.padicTower B Y 2 ((im₂) q)).obj (op n)) := by
  let h := @LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput
    B 2 Nat.fact_prime_two (ad₂) (ov₂) (sh₂) _ _ _ _ f j _ _ _ (lowerShriekConstructibilityInput B) G q
  let := h.fst
  let D := @LAdicSheaf.lowerShriekTowerLES B 2 Nat.fact_prime_two (ad₂) (ov₂) (sh₂) _ _ _ f j G q
  have z : IsZero (D.stableImageTower.obj (op n)) :=
    IsZero.of_mono (D.stableImageSub n).arrow (quasiFinite_adicShriekTower_isZero B f j G q pos n)
  exact z.of_iso ((@LAdicSheaf.padicTowerHigherDirectImageShriekIso B 2 Nat.fact_prime_two
    (ad₂) (ov₂) (sh₂) _ _ _ _ f j G q h).app (op n))

end Adic

section SignedRank

/-- A separated quasi-finite morphism of finite presentation has
finitely many lifts of every geometric point. -/
theorem quasiFinite_finiteGeometricLifts {X Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (π : X ⟶ Y) [IsSeparated π] [LocallyQuasiFinite π] [LocallyOfFinitePresentation π] [QuasiCompact π]
    (y : GeometricPoint Y) : Finite {v : y.source ⟶ X // v ≫ π = y.hom} := by
  obtain ⟨T,a,g,oa,_,fin,_,eq⟩ := Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_finitePresentation_factorization π
  let : Finite {v : y.source ⟶ T // v ≫ g = y.hom} := finite_geometricPointLifts g y
  let mapLift (v : {v : y.source ⟶ X // v ≫ π = y.hom}) : {v : y.source ⟶ T // v ≫ g = y.hom} :=
    ⟨v.val ≫ a,by rw [Category.assoc,← eq,v.property]⟩
  exact Finite.of_injective mapLift (fun x y h ↦ Subtype.ext ((cancel_mono a).mp (congrArg Subtype.val h)))

/-- On a quasi-finite chart the actual residual signed compact direct
image computes the positive shared rank of BETTI and WEIL2 at each
parameter. Only its fibre identification with the phase domain is
needed because every positive cohomology sheaf vanishes. -/
theorem quasiFinite_signedStalkRank {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [Algebra k A] {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (π : Spec (.of A) ⟶ Y) [IsSeparated π] [LocallyQuasiFinite π] [LocallyOfFinitePresentation π] [QuasiCompact π]
    (J : CompactificationOf (Over.mk π)) (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A)
    {p n b : ℕ} (phase : Phase k p n) (size : phase.bounded b) (odd : ringChar k ≠ 2)
    (base : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (c : Katz.FiniteCharacterResidue ι ψ) (z : Vec (Alg k) p) (s : GeometricPoint Y)
    (chart : {v : s.source ⟶ Spec (.of A) // v ≫ π = s.hom} ≃ phase.domain z) (i : ℕ) :
    (base.withGeometricRanks ι).rank phase ψ z (i+1) =
      Module.finrank c.S (((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{1} c.S)).obj
        (PhasePair.relativeCompactCohomology c.S π J (finiteEtaleSignedCoefficient c.reduction u et r c.character) (i+1:ℕ))) := by
  let C := finiteEtaleSignedCoefficient c.reduction u et r c.character
  let := quasiFinite_finiteGeometricLifts π s
  have finite : Finite (phase.domain z) := Finite.of_equiv _ chart
  rw [geometricRanks_finiteFibre_positive base ι phase size z (Set.toFinite _) odd ψ i]
  let H := PhasePair.relativeCompactCohomology c.S π J C (i+1:ℕ)
  have kill : 2 • 𝟙 C = 0 := by
    apply (sheafToPresheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{1} c.S)).map_injective
    rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Functor.map_zero]
    ext W x
    have two : (2 : c.S) = 0 := by simpa using CharP.cast_eq_zero c.S 2
    simp [← Nat.cast_smul_eq_nsmul c.S,two]
  have vanish : IsZero H := (quasiFinite_lowerShriekHomology_isZero π J c.S C 2 (by decide)
    kill (i+1) (by omega)).of_iso
      (lowerShriekHomologyIsoHomologyDerivedLowerShriek c.S π J C (i+1:ℕ)).symm
  have : Subsingleton (((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{1} c.S)).obj H) :=
    ModuleCat.isZero_iff_subsingleton.mp ((Scheme.pointSmallEtale s.hom).sheafFiber.map_isZero vanish)
  exact Module.finrank_zero_of_subsingleton.symm

end SignedRank

end DimensionGrowth.Fourier
