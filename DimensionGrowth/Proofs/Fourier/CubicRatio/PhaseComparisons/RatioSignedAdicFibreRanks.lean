/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRawCompactFiniteness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSignedAdicCompactRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange

/-! The geometric compact rank of the signed character-order tower equals the dimension of the
rationalized stalk of the dyadic compact row. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections EtaleLinearHom
  DimensionGrowth.Fourier ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

section Geometric
variable (R : Type) [CommRing R] {X Y Z : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {f : X ⟶ Y} {s : Spec (.of Ω) ⟶ Y} {t : Z ⟶ X} {p : Z ⟶ Spec (.of Ω)}
    (sq : IsPullback t p f s) (J : CompactificationOf (Over.mk f)) [IsSeparated p] [LocallyOfFiniteType p]
    [QuasiCompact p] (L : CompactificationOf (Over.mk p)) {I : Type} [SmallCategory I]
    (T : I ⥤ EtaleModules.{0,0} R X) (tors : ∀ m, ∃ b : ℕ, (2^b : ℕ) • 𝟙 (T.obj m) = 0)
local notation "S" => (Scheme.pointSmallEtale s).sheafFiber (A:=ModuleCat.{1} R)
local notation "Γ" => etaleModuleGlobalSections.{0,0} R (Spec (.of Ω))
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} R h
include sq tors in
/-- Proper base change at a geometric point on the whole diagram, allowing
an independently chosen compactification of its Cartesian fibre. -/
def compactRow_geometricFibreDiagram (q : ℕ) :
    (T ⋙ lowerShriekHomology R f J q) ⋙ (S) ≅
      (T ⋙ (pb t)) ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        compactlySupportedCohomologyGroup.{0,0} Ω p L R q := by
  let point : (pb s) ⋙ (Γ) ≅ (S) := etaleModuleInverseImageGlobalSectionsIsoSheafFiber.{0,0} R Ω s ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _) ((Scheme.pointSmallEtale s).uliftPresheafFiberIso (A:=ModuleCat.{1} R))
  let P : ObjectProperty (EtaleModules.{0,0} R X) := fun M ↦ ∃ b : ℕ, (2^b : ℕ) • 𝟙 M = 0
  let bc := lowerShriekHomologyBaseChangeIso R sq J L P (fun M h ↦ ⟨2^h.choose,pow_pos (by decide) _,h.choose_spec⟩) q
  exact Functor.isoWhiskerLeft (T ⋙ lowerShriekHomology R f J q) point.symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (P.lift T tors) bc.symm) (Γ) ≪≫
    Functor.isoWhiskerLeft (T ⋙ (pb t)) (geometricCompact_atPoint p L q R).symm
end Geometric

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A] [ConnectedSpace (Spec (.of A))]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale A (Cover u)) (x : GeometricPoint (Spec (.of A)))
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (Y : B.Scheme) [IsNoetherian Y.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ Y) (C : TauCeti.Compactification (B.inclusion.map g))
local notation "V" => Spec (.of A)
local notation "X₀" => B.obj (V) hA
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "scalar" => algebraMap ℤ_[2] (O)
attribute [local instance 2000] signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "J" => stacksCompactification C
local notation "A₂" => LAdicSheaf.padicTower B (X₀) 2 (G)
local notation "T" => signedPrecisionDiagram ι ψ u et r
local notation "row" q:arg => (A₂) ⋙ lowerShriekHomology ℤ_[2] (B.inclusion.map g) (J) q
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "rawRank" q:arg s:arg => Module.finrank ℚ_[2] ((rat).obj (limit ((row q) ⋙ (Scheme.pointSmallEtale s).sheafFiber)))
local notation "rank" L:arg t:arg q:arg => compactTowerRank (L).j
  ((signedTower (k:=k) r u et) ⋙ arithmeticPullback t (ModuleCat.{0} (Integral k))) ι ψ q

/-- The rationalized raw compact stalk has the original geometric compact
rank times the degree of the character field over the dyadic rationals. -/
theorem signedCompactStalk_rank {Ω : Type} [Field Ω] [IsAlgClosed Ω] {Z : Scheme.{0}}
    {s : Spec (.of Ω) ⟶ Y.obj} {t : Z ⟶ (V)} {p : Z ⟶ Spec (.of Ω)}
    (sq : IsPullback t p (B.inclusion.map g) s) [IsSeparated p] [LocallyOfFiniteType p]
    [QuasiCompact p] (L : TauCeti.Compactification p) (q : ℕ) (odd : ringChar k ≠ 2) :
    (rawRank q s) = Module.finrank ℚ_[2] ↥(characterCoefficientField ι ψ) * (rank L t q) := by
  let j := stacksCompactification L
  let H := DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω p j ℤ_[2] (q:ℤ)
  let F₀ := (T) ⋙ etaleModuleInverseImage.{0,0} (O) t
  let res := etaleModuleRestrictScalars (scalar) Z
  let cmp := compactRow_geometricFibreDiagram ℤ_[2] sq (J) j (A₂) (fun m ↦
    ⟨m.unop+1,LAdicSheaf.padicTower_annihilated B (X₀) 2 (G) m.unop⟩) q
  let a := Functor.isoWhiskerRight (signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd).symm
    (etaleModuleInverseImage.{0,0} ℤ_[2] t)
  let c := Functor.isoWhiskerLeft (Deligne.positivePrecision ⋙ (T)) (etaleModuleInverseImageRestrictScalars (scalar) t)
  let sys := cmp ≪≫ Functor.isoWhiskerRight (a ≪≫ c) H
  let e := (rat).mapIso (HasLimit.isoOfNatIso sys ≪≫ Functor.Initial.limitIso Deligne.positivePrecision (F₀ ⋙ res ⋙ H))
  exact e.toLinearEquiv.finrank_eq.trans ((multiplierCompactOrderRank_dyadic p j q ι ψ F₀).trans
    (congrArg (_ * ·) (pulledSignedOrderRank_eq_compactTowerRank ι ψ r u et t p L odd q)))

variable [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]

include unit two x in
/-- Vanishing of the geometric compact rank on Cartesian fibres over a fixed
algebraically closed field kills the original relative signed row. -/
theorem signedRowVanishes_of_geometricCompactRanks {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (q : ℕ) (odd : ringChar k ≠ 2)
    (van : ∀ (s : Spec (.of Ω) ⟶ Y.obj), s ≫ f = Spec.algebraMap K Ω →
      ∃ (Z : Scheme.{0}) (t : Z ⟶ (V)) (p : Z ⟶ Spec (.of Ω)) (L : TauCeti.Compactification p),
        IsPullback t p (B.inclusion.map g) s ∧ (rank L t q) = 0) :
    signedRowVanishes C ι ψ r u et q := by
  apply signedRowVanishes_of_adicFieldPoints ι ψ r u unit two et x B hA Y g C f q odd (Ω:=Ω)
  intro s hs
  obtain ⟨Z,t,p,L,sq,v⟩ := van s hs
  have : IsSeparated p := MorphismProperty.of_isPullback (P:=@IsSeparated) sq inferInstance
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) sq inferInstance
  have : QuasiCompact p := MorphismProperty.of_isPullback (P:=@QuasiCompact) sq inferInstance
  have fin := @rawCompactStalk_finite B (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B)
    (signedAdicGenericSheafify B) (X₀) Y _ _ g _ _ _ (J) (G) q ⟨Ω,s⟩
  apply @adicCompactStalkZero_of_rawStalk B (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B)
    (signedAdicGenericSheafify B) (X₀) Y _ _ g _ _ _ (J) (G) q ⟨Ω,s⟩
  have h := signedCompactStalk_rank ι ψ r u unit two et x B hA Y g C sq L q odd
  rw [v,mul_zero] at h
  exact (Module.finrank_zero_iff (R:=ℚ_[2])).mp h

end DimensionGrowth.RatioLeray
