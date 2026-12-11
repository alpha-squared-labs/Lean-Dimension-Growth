/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightPulledFiniteChartRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericZeroFiniteChart
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialDenseRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightImageParameterOpen

/-! A family whose generic fibre has dimension at most zero has a single
affine companion locus for every compact degree of its original order tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Frobenius Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" h:arg => etaleModuleInverseImage.{0,0} (O) (h)

/-- Descent across a finite radicial change over a parameter open preserves
one affine locus for the entire prescribed family of original rows. -/
theorem finiteRealizableOpen_of_radicialChart {Q : Type} {S T : Scheme.{0}} [IsIntegral S] [IsNormal S] [IsIntegral T]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (V : S.Opens) (ne : (V : Set S).Nonempty) (θ : T ⟶ V)
    [IsFinite θ] [UniversalHomeomorphism θ] [LocallyOfFiniteType θ] (W : T.Opens) [IrreducibleSpace W.toScheme] [IsNormal W.toScheme]
    (w : GeometricPoint W.toScheme) (D : Q → ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) S)
    (good : ∀ i, finiteRealizableOnOpen ι ψ ((θ ≫ V.ι) ≫ f) (D i ⋙ pull (θ ≫ V.ι)) W w) :
    ∃ U : S.Opens, IsAffineOpen U ∧ (U : Set S).Nonempty ∧ ∀ [IrreducibleSpace U.toScheme] (u : GeometricPoint U.toScheme) (i : Q),
      finiteRealizableOnOpen ι ψ f (D i) U u := by
  have : Nonempty V.toScheme := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have upstairs (i : Q) : finiteRealizableOnOpen ι ψ (θ ≫ V.ι ≫ f) ((D i ⋙ pull V.ι) ⋙ pull θ) W w := by
    let e := Functor.isoWhiskerLeft (D i) (etaleModuleInverseImageCompIso (O) θ V.ι) ≪≫ (Functor.associator (D i) (pull V.ι) (pull θ)).symm
    obtain ⟨l,r⟩ := good i
    simp only [Category.assoc] at r
    exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal w (W.ι ≫ θ ≫ V.ι ≫ f) (Functor.isoWhiskerRight e (pull W.ι)) l r
  obtain ⟨U,aff,neU,it,rows⟩ := exists_finiteRealizableOpen_of_radicial ι ψ (V.ι ≫ f) θ (fun i ↦ D i ⋙ pull V.ι) W w upstairs
  obtain ⟨z,hz⟩ := neU
  let y := geometricPointAt U.toScheme ⟨z,hz⟩
  refine ⟨V.ι ''ᵁ U,aff.image_of_isOpenImmersion V.ι,⟨V.ι z,V.ι.apply_mem_image_iff.mpr hz⟩,?_⟩
  intro ir u i
  exact finiteRealizableOnOpen_image ι ψ f (D i) V U y u (rows y i)

variable (B : BigEtaleSite.{0}) {X S : B.Scheme} [IsNoetherian X.obj]
    [IsIntegral S.obj] [IsNormal S.obj] (g : X ⟶ S) [IsSeparated (B.inclusion.map g)] [LocallyOfFiniteType (B.inclusion.map g)]
    [QuasiCompact (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (lc : ∀ t, IsFiniteTypeLocallyConstant (characterOrder ι ψ) X.obj.smallEtaleTopology (D.obj t))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))

include lc kill lisse real model in
/-- Without any smoothness or reducedness assumption on the source, the
finite lisse levels and real companions of all original compact rows live
on one nonempty affine parameter open when the generic fibre has dimension
at most zero. -/
theorem genericZero_compactOrderRows (bound : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 0) :
    ∃ U : S.obj.Opens, IsAffineOpen U ∧ (U : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace U.toScheme] (x : GeometricPoint U.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J i) U x := by
  let g₀ : X.obj ⟶ S.obj := B.inclusion.map g
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,W,_,mem,norm,finiteW,etaleW⟩ := exists_radicialFiniteEtaleNormalChart f g₀ bound
  have : LocallyOfFiniteType θ := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType θ).mp fin).2
  let τ := θ ≫ V.ι
  let P := pullback τ g₀
  let b : P ⟶ X.obj := pullback.snd τ g₀
  let h : P ⟶ T := pullback.fst τ g₀
  let Z := P.nilradical.subscheme
  let r : Z ⟶ P := P.nilradical.subschemeι
  have : LocallyOfFiniteType τ := locallyOfFiniteType_comp θ V.ι
  have : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType (pullback.snd τ g₀))
  have : IsSeparated h := inferInstanceAs (IsSeparated (pullback.fst τ g₀))
  have : LocallyOfFiniteType h := inferInstanceAs (LocallyOfFiniteType (pullback.fst τ g₀))
  have : QuasiCompact h := inferInstanceAs (QuasiCompact (pullback.fst τ g₀))
  have : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion P.nilradical.subschemeι)
  have : Surjective r := ((universalHomeomorphism_iff_integral_universallyInjective_surjective r).mp (universalHomeomorphism_nilradical_subschemeι P)).2.2
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (τ ≫ f)
  have : IsNoetherian T := ⟨⟩
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian h
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian P := ⟨⟩
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace r
  have : IsNoetherian Z := ⟨⟩
  have inT : B.Contains T := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact θ (BigEtaleOver.contains_opens B S.property V)
  let T' := B.obj T inT
  let P' := B.obj P (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact h inT)
  let Z' := B.obj Z (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact r P'.property)
  let τ' : T' ⟶ S := ObjectProperty.homMk τ
  let b' : P' ⟶ X := ObjectProperty.homMk b
  let h' : P' ⟶ T' := ObjectProperty.homMk h
  let r' : Z' ⟶ P' := ObjectProperty.homMk r
  have : IsNoetherian T'.obj := ‹IsNoetherian T›
  have : IsNoetherian P'.obj := ‹IsNoetherian P›
  have : IsNoetherian Z'.obj := ‹IsNoetherian Z›
  have : LocallyOfFiniteType (B.inclusion.map τ') := ‹LocallyOfFiniteType τ›
  have : LocallyOfFiniteType (B.inclusion.map b') := ‹LocallyOfFiniteType b›
  have : LocallyOfFiniteType (B.inclusion.map h') := ‹LocallyOfFiniteType h›
  have : IsSeparated (B.inclusion.map h') := ‹IsSeparated h›
  have : IsClosedImmersion (B.inclusion.map r') := ‹IsClosedImmersion r›
  have : Surjective (B.inclusion.map r') := ‹Surjective r›
  have : IsFinite ((B.inclusion.map r' ≫ B.inclusion.map h') ∣_ W) := finiteW
  have : Etale ((B.inclusion.map r' ≫ B.inclusion.map h') ∣_ W) := etaleW
  have sq : IsPullback b h g₀ τ := (IsPullback.of_hasPullback τ g₀).flip
  have : Nonempty W.toScheme := ⟨⟨_,mem⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let w := geometricPointAt W.toScheme ⟨_,mem⟩
  apply finiteRealizableOpen_of_radicialChart ι ψ f V ne θ W w
  intro i
  exact compactOrderRows_on_reducedFiniteEtaleChart ι ψ B g J τ' b' h' sq r' ((J.baseChange sq).restrictClosed r) f D lc kill G lisse real prec model W
    isGeometricallyUnibranch_of_isNormal w i

end DimensionGrowth.Deligne
