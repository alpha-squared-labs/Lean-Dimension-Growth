/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothOneOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightNormalImageRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightOpenReducedRows

/-! Pass from a normal chart of the reduced pullback with a smooth source
open to one companion locus for the original base-changed compact rows. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Frobenius Topology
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
    (B : BigEtaleSite.{0}) {X S Y T Z : B.Scheme} [IsNoetherian X.obj]
    [IsNoetherian Y.obj] [IsNoetherian T.obj] [IsNoetherian Z.obj]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" h:arg => etaleModuleInverseImage.{0,0} (O) (h)
variable (g : X ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (τ : T ⟶ S) [LocallyOfFiniteType (B.inclusion.map τ)] (a : Y ⟶ X) [LocallyOfFiniteType (B.inclusion.map a)]
    (h : Y ⟶ T) [IsSeparated (B.inclusion.map h)] [LocallyOfFiniteType (B.inclusion.map h)]
    (sq : IsPullback (B.inclusion.map a) (B.inclusion.map h) (B.inclusion.map g) (B.inclusion.map τ)) (r : Z ⟶ Y) [IsClosedImmersion (B.inclusion.map r)] [Surjective (B.inclusion.map r)]
    (L : CompactificationOf (Over.mk ((B.inclusion.map r) ≫ (B.inclusion.map h)))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (d : ℕ) (resid : ResiduallyGeneratedPrecisionFamily (characterOrder ι ψ) (2^d) (fun _ : Unit ↦ D))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 ((B.inclusion.map g) ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (weight : ℤ) (wt : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G (p^n) (ι.comp (algebraMap ℚ_[2] Coeff)) weight)
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))

include card away sq L resid kill lisse real wt model in
/-- The prescribed normal affine chart of the reduced base change yields
a single normal open of the original parameter cover for all degrees. -/
theorem compactOrderRows_on_genericOneNormalChart (W : T.obj.Opens) [IsIntegral W.toScheme] [IsNormal W.toScheme] [IsAffine W.toScheme]
    (dim : topologicalKrullDim (((B.inclusion.map r ≫ B.inclusion.map h) ∣_ W).fiber (genericPoint W.toScheme)) ≤ 1)
    (geo : topologicalKrullDim (((B.inclusion.map r ≫ B.inclusion.map h) ∣_ W).fiber (genericPoint W.toScheme)) ≤ 0 ∨
      IrreducibleSpace ((B.inclusion.map r ≫ B.inclusion.map h) ⁻¹ᵁ W).toScheme ∧
        ∃ C : ((B.inclusion.map r ≫ B.inclusion.map h) ⁻¹ᵁ W).toScheme.Opens, (C : Set ((B.inclusion.map r ≫ B.inclusion.map h) ⁻¹ᵁ W).toScheme).Nonempty ∧ Smooth (C.ι ≫ (B.inclusion.map r ≫ B.inclusion.map h) ∣_ W)) :
    ∃ H : T.obj.Opens, IsAffineOpen H ∧ (H : Set T.obj).Nonempty ∧ IsNormal H.toScheme ∧ ∀ [IrreducibleSpace H.toScheme] (y : GeometricPoint H.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ (B.inclusion.map τ ≫ f) ((D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J i) ⋙ pull (B.inclusion.map τ)) H y := by
  have : IsNoetherian (B.inclusion.obj Z) := ‹IsNoetherian Z.obj›
  have : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
  have : IsNoetherian (B.inclusion.obj T) := ‹IsNoetherian T.obj›
  have fin := ((IsClosedImmersion.iff_isFinite_and_mono _).mp ‹IsClosedImmersion (B.inclusion.map r)›).1
  have : LocallyOfFiniteType (B.inclusion.map r) := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp fin).2
  let h₀ := B.inclusion.map r ≫ B.inclusion.map h
  have : LocallyOfFiniteType h₀ := locallyOfFiniteType_comp (B.inclusion.map r) (B.inclusion.map h)
  have : IsSeparated h₀ := inferInstanceAs (IsSeparated (B.inclusion.map r ≫ B.inclusion.map h))
  let A := h₀ ⁻¹ᵁ W
  let U := B.obj A.toScheme (BigEtaleOver.contains_opens B Z.property A)
  let N := B.obj W.toScheme (BigEtaleOver.contains_opens B T.property W)
  let q : U ⟶ N := ObjectProperty.homMk (h₀ ∣_ W)
  let m : U ⟶ X := ObjectProperty.homMk (A.ι ≫ B.inclusion.map r ≫ B.inclusion.map a)
  have : IsLocallyNoetherian (B.inclusion.obj Z) := @IsNoetherian.toIsLocallyNoetherian (B.inclusion.obj Z) inferInstance
  have : TopologicalSpace.NoetherianSpace A.toScheme := A.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian A.toScheme := isLocallyNoetherian_of_isOpenImmersion A.ι
  have : IsNoetherian A.toScheme := ⟨⟩
  have : IsNoetherian U.obj := ‹IsNoetherian A.toScheme›
  have : IsIntegral N.obj := ‹IsIntegral W.toScheme›
  have : IsNormal N.obj := ‹IsNormal W.toScheme›
  have : IsAffine N.obj := ‹IsAffine W.toScheme›
  have : IsSeparated (B.inclusion.map q) := inferInstanceAs (IsSeparated (h₀ ∣_ W))
  have : LocallyOfFiniteType (B.inclusion.map q) := inferInstanceAs (LocallyOfFiniteType (h₀ ∣_ W))
  have : LocallyOfFiniteType (B.inclusion.map m) := locallyOfFiniteType_comp A.ι (B.inclusion.map r ≫ B.inclusion.map a)
  let fN := W.ι ≫ B.inclusion.map τ ≫ f
  have : LocallyOfFiniteType fN := locallyOfFiniteType_comp W.ι (B.inclusion.map τ ≫ f)
  have : IsNoetherian (B.inclusion.obj U) := ‹IsNoetherian U.obj›
  have : IsLocallyNoetherian N.obj := LocallyOfFiniteType.isLocallyNoetherian fN
  have : IsNoetherian N.obj := ⟨⟩
  have : IsNoetherian (B.inclusion.obj N) := ‹IsNoetherian N.obj›
  have : QuasiCompact (B.inclusion.map q) := quasiCompact_of_compactSpace _
  have sq' : IsPullback A.ι (B.inclusion.map q) h₀ W.ι := (isPullback_morphismRestrict h₀ W).flip
  let M := L.baseChange sq'
  have : JacobsonSpace (B.inclusion.obj X) := LocallyOfFiniteType.jacobsonSpace (B.inclusion.map g ≫ f)
  have closed (y : closedPoints U.obj) : (B.inclusion.map m).base y.val ∈ closedPoints X.obj := (B.inclusion.map m).closedPoints_subset_preimage_closedPoints y.property
  have re := LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) m real closed
  have we := LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage X 2 m (B.inclusion.map g ≫ f) wt closed
  have eq : B.inclusion.map m ≫ B.inclusion.map g ≫ f = B.inclusion.map q ≫ fN := by
    change (A.ι ≫ B.inclusion.map r ≫ B.inclusion.map a) ≫ B.inclusion.map g ≫ f = B.inclusion.map q ≫ W.ι ≫ B.inclusion.map τ ≫ f
    simp only [Category.assoc,sq.w_assoc,←sq'.w_assoc,h₀]
  simp only [eq] at re we
  have exp (t : ℕᵒᵖ) : ∃ n : ℕ, (2^n : ℕ) • 𝟙 ((pull (B.inclusion.map m)).obj (D.obj t)) = 0 := by
    obtain ⟨n,e⟩ := kill t
    exact ⟨n,by rw [←(pull (B.inclusion.map m)).map_id,←Functor.map_nsmul,e,Functor.map_zero]⟩
  have ht (t : ℕᵒᵖ) : ∃ n : ℕ, 0 < n ∧ n • 𝟙 (D.obj t) = 0 := by
    obtain ⟨n,e⟩ := kill t
    exact ⟨2^n,by positivity,e⟩
  let D' := D ⋙ pull (B.inclusion.map m)
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have res := resid.inverseImage (B.inclusion.map m)
  have modl := orderModel_inverseImage (algebraMap ℤ_[2] (O)) B m G D prec model
  have result : ∃ V : N.obj.Opens, IsAffineOpen V ∧ (V : Set N.obj).Nonempty ∧ ∀ [IrreducibleSpace V.toScheme] (y : GeometricPoint V.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ fN (D' ⋙ lowerShriekHomology (O) (B.inclusion.map q) M i) V y := by
    rcases geo with low | ⟨ir,C,ne,sm⟩
    · exact genericZero_compactOrderRows ι ψ B q M fN D' (res.choose ()) exp (LAdicSheaf.inverseImage m G) (lisse.inverseImage m) re prec modl low
    · have : IrreducibleSpace U.obj := ir
      have : Smooth (C.ι ≫ B.inclusion.map q) := sm
      exact genericOne_smoothOpen_compactOrderRows ι ψ p n card away B q M fN D' exp d res (LAdicSheaf.inverseImage m G)
        (lisse.inverseImage m) re weight we prec modl dim C ne
  obtain ⟨V,aff,⟨v,mem⟩,good⟩ := result
  have : Nonempty V.toScheme := ⟨⟨v,mem⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsNormal V.toScheme := isNormal_of_isOpenImmersion V.ι
  let x := geometricPointAt V.toScheme ⟨v,mem⟩
  let H := W.ι ''ᵁ V
  have : IsNormal H.toScheme := isNormal_of_isOpenImmersion (W.ι.isoImage V).inv
  refine ⟨H,aff.image_of_isOpenImmersion W.ι,⟨W.ι v,W.ι.apply_mem_image_iff.mpr mem⟩,this,?_⟩
  intro ir y i
  have e := openReducedBaseChange_compactRowIso sq (B.inclusion.map r) sq' J L M D ht i
  apply finiteRealizableOnOpen_normalImage ι ψ (B.inclusion.map τ ≫ f) _ W.ι V x y
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal x (V.ι ≫ fN) (Functor.isoWhiskerRight e (pull V.ι)) (good x i).1 (good x i).2

end DimensionGrowth.Deligne
