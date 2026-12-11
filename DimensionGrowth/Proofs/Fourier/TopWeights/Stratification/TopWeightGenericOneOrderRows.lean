/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericOneNormalChart
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightPulledGenericOneChartRows

/-! The generic-dimension-one induction step for an arbitrary irreducible
source. The finite radicial reduction produces the smooth open and the
original compact coefficient towers descend on one common parameter open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (away : 2 ≠ p)
    (B : BigEtaleSite.{0}) {X S : B.Scheme} [IsNoetherian X.obj] [IrreducibleSpace X.obj]
    [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (g : X ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0)
    (d : ℕ) (resid : ResiduallyGeneratedPrecisionFamily (characterOrder ι ψ) (2^d) (fun _ : Unit ↦ D))
    (G : LAdicSheaf.{0,1} B X 2) (ls : G.IsLisse)
    (re : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (weight : ℤ) (wt : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G (p^n) (ι.comp (algebraMap ℚ_[2] Coeff)) weight)
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)

include card away kill resid ls re wt model in
/-- For an irreducible source with generic fibre of dimension at most
one, the original compact order towers are finite lisse with real
companions on one common nonempty affine parameter open, simultaneously
for every mark and every integer degree. -/
theorem genericOne_compactOrderRows
    (bound : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 1) :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (row i) W y := by
  let g₀ : X.obj ⟶ S.obj := B.inclusion.map g
  have : IsNoetherian (B.inclusion.obj X) := ‹IsNoetherian X.obj›
  have : IsLocallyNoetherian S.obj := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S.obj := ⟨⟩
  have : IsNoetherian (B.inclusion.obj S) := ‹IsNoetherian S.obj›
  have : QuasiCompact (B.inclusion.map g) := quasiCompact_of_compactSpace _
  have : QuasiCompact g₀ := ‹QuasiCompact (B.inclusion.map g)›
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,W,wa,mem,norm,iw,dim,geo⟩ := exists_radicialNormalOneChart f g₀ bound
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
  have sq : IsPullback b h g₀ τ := (IsPullback.of_hasPullback τ g₀).flip
  have : IsAffine W.toScheme := wa
  obtain ⟨H,_,⟨v,hv⟩,hn,good⟩ := compactOrderRows_on_genericOneNormalChart ι ψ p n card away B g J τ' b' h' sq r'
    ((J.baseChange sq).restrictClosed r) f D d resid kill G ls re weight wt prec model W dim geo
  have : Nonempty H.toScheme := ⟨⟨v,hv⟩⟩
  have : IsIntegral H.toScheme := isIntegral_of_isOpenImmersion (show H.toScheme ⟶ T from H.ι)
  let x := geometricPointAt H.toScheme ⟨v,hv⟩
  exact finiteRealizableOpen_of_radicialChart ι ψ f V ne θ H x _ (good x)

end DimensionGrowth.Deligne
