/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedCurveIntermediateModels
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveOrderParameterOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedIteratedPrecision
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeIntermediateSquare
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactRowAmplitudeOpen
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion

/-! The actual signed composite of two smooth affine curve families,
after the intermediate shrink on which the first curve rows are lisse. -/
public noncomputable section
open Topology AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  qsNoetherian etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Algebra k A]
    [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale A (Cover u)) (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0})
    (hA : B.Contains (Spec (.of A))) (W : B.Scheme) [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
local notation "X₀" => B.obj (Spec (.of A)) hA
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "row" i:arg => (P) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)



local notation "gm" g:arg => B.inclusion.map (g)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (gm j)
local notation "raw" q:arg a:arg h:arg N:arg U:arg i:arg =>
  (((P) ⋙ pull a) ⋙ lowerShriekHomology (O) (gm q ≫ gm h) (N) (i)) ⋙ etaleModuleInverseImage (O) (U).ι

private theorem characterRealizable_congrBase {k K : Type} [Field k] [Fintype k] [Field K] [Finite K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {V : Scheme.{0}} [IrreducibleSpace V]
    (y : GeometricPoint V) {f f' : V ⟶ Spec (.of K)} [LocallyOfFiniteType f] [LocallyOfFiniteType f']
    {D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) V} (ar : f = f') (h : isRealizableCharacterTower ι ψ y f D) :
    isRealizableCharacterTower ι ψ y f' D := by
  subst f'
  exact h

include unit two x J in
/-- The intermediate open is fixed before choosing an outer smooth
affine curve family. On a single nonempty target open the original
relative compact rows admit real companions in every integral degree. -/
theorem signedOuterCurveComposite_of_stableRows [Smooth (gm g)] (odd : ringChar k ≠ 2)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p)
    (S : B.Scheme) [IsNoetherian S.obj] [IsReduced S.obj] [IrreducibleSpace S.obj]
    (s : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (stable :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)], Set.range (B.inclusion.map j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (g' : Y ⟶ V) [LocallyOfFiniteType (B.inclusion.map g')]
        [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')] (J' : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (y : GeometricPoint V.obj) (i : ℕ),
          let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G)) i
          let D := (row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map j)
          let fV := B.inclusion.map j ≫ f
          FiniteLissePrecisionAt ι ψ y D ∧ isRealizableCharacterTower ι ψ y fV D ∧
            T.IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 fV T (p^n) (i₀) i ∧
            DyadicallyIsogenous (LAdicSheaf.padicTower B V 2 T)
              (D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) V.obj)) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (gm j)], Set.range (gm j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (q : Y ⟶ V) [LocallyOfFiniteType (gm q)] [QuasiCompact (gm q)] [IsSeparated (gm q)], IsPullback (gm a) (gm q) (gm g) (gm j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (h : V ⟶ S) [LocallyOfFiniteType (gm h)] [QuasiCompact (gm h)] [IsSeparated (gm h)]
        [SmoothOfRelativeDimension 1 (gm h)] [IsAffineHom (gm h)],
        gm j ≫ f = gm h ≫ s → ∀ (N : CompactificationOf (Over.mk (gm q ≫ gm h))),
        ∃ O₀ : S.obj.Opens, (O₀ : Set S.obj).Nonempty ∧ ∀ U : S.obj.Opens, U ≤ O₀ →
          ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (z : GeometricPoint U.toScheme) (i : ℤ),
            FiniteLissePrecisionAt ι ψ z (raw q a h N U i) ∧ isRealizableCharacterTower ι ψ z (U.ι ≫ s) (raw q a h N U i) := by
  have generic : genericPoint S.obj ∈ genericPoints S.obj := by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _
  obtain ⟨A₁,n₁,first⟩ := stable
  obtain ⟨A₂,n₂,second⟩ := signedIteratedCompactRows_finiteLisse ι ψ r u et unit odd B hA (gm g) J generic
  refine ⟨A₁ ⊓ A₂,nonempty_preirreducible_inter A₁.isOpen A₂.isOpen n₁ n₂,?_⟩
  intro V Y _ _ j _ sub a q _ _ _ sq _ uni h _ _ _ _ _ ar N
  have : Smooth (gm h) := SmoothOfRelativeDimension.smooth 1 _
  have ht (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((P).obj t) = 0 :=
    ⟨2^(t.unop+1),pow_pos (by decide) _,selectedOrderDiagram_exponent r u OpenClosedCut.retain ι ψ et t⟩
  have : IsNoetherian (B.inclusion.obj Y) := inferInstanceAs (IsNoetherian Y.obj)
  have : IsNoetherian (B.inclusion.obj V) := inferInstanceAs (IsNoetherian V.obj)
  have : IsNoetherian (B.inclusion.obj S) := inferInstanceAs (IsNoetherian S.obj)
  have : IrreducibleSpace (B.inclusion.obj S) := inferInstanceAs (IrreducibleSpace S.obj)
  let y := geometricPointAt V.obj (genericPoint V.obj)
  let T := J.baseChange sq
  let L : CompactificationOf (Over.mk (gm h)) := Classical.choice IsCofiltered.nonempty
  have ht' (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull a).obj ((P).obj t)) = 0 := by
    obtain ⟨m,pos,kill⟩ := ht t
    exact ⟨m,pos,EtaleCompactSections.coefficientAnnihilator_map (pull a) kill⟩
  apply compactOrderRows_commonFiniteAmplitudeOpen ι ψ (gm q ≫ gm h) N ((P) ⋙ pull a) ht' s
  intro i
  have data := first V Y j (sub.trans inf_le_left) a q T sq uni y
  let D (b : Fin (i+1)) := (row (b:ℕ)) ⋙ pull j
  let F (b : Fin (i+1)) := LAdicSheaf.higherDirectImageShriek B 2 q T (LAdicSheaf.inverseImage a (G)) (b:ℕ)
  let w (b : Fin (i+1)) := ((b:ℕ):ℤ)
  have re (b : Fin (i+1)) : isRealizableCharacterTower ι ψ y (gm h ≫ s) (D b) :=
    characterRealizable_congrBase ι ψ y ar (data (b:ℕ)).2.1
  have wt (b : Fin (i+1)) : LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 (gm h ≫ s) (F b) (p^n) (i₀) (w b) :=
    (data (b:ℕ)).2.2.2.1.congr ar
  obtain ⟨C,ne,good⟩ := curveOrderRows_realizableOnOpen ι ψ p n card hp B uni y h L s D F w (𝟭 _)
    (fun b ↦ (data (b:ℕ)).2.2.2.2) (fun b ↦ (data (b:ℕ)).1) re (fun b ↦ (data (b:ℕ)).2.2.1) wt
  obtain ⟨E,mem,lisse⟩ := second V uni y (gm j) (sub.trans inf_le_right) (gm h) L
  refine ⟨C ⊓ E,nonempty_preirreducible_inter C.isOpen E.isOpen ne ⟨_,mem⟩,fun U sub' _ uni' z ↦ ?_⟩
  have lf := lisse U (sub'.trans inf_le_right) uni' z
  apply characterComposite_onIntermediateSquare ι ψ (gm g) J (gm j) (gm h) L (gm q) (gm a) sq T N (P) ht U uni' z (U.ι ≫ s) i
  · exact fun b _ a ↦ lf b a
  · intro b hb
    let t : Fin (i+1) := ⟨b,Nat.lt_succ_of_le hb⟩
    have eqn : ((i-b : ℕ) : ℤ) = (i:ℤ)-b := Nat.cast_sub hb
    rw [←eqn]
    exact good U (sub'.trans inf_le_left) uni' z t (i-b) (lf b (i-b : ℕ))

include unit two x J in
/-- The intermediate open is fixed before choosing an outer smooth
affine curve family. On a single nonempty target open the original
relative compact rows admit real companions in every integral degree. -/
theorem signedTwoCurveComposite_realizable [IsAffineHom (gm g)] [SmoothOfRelativeDimension 1 (gm g)] (odd : ringChar k ≠ 2)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p)
    (S : B.Scheme) [IsNoetherian S.obj] [IsReduced S.obj] [IrreducibleSpace S.obj]
    (s : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (gm j)], Set.range (gm j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (q : Y ⟶ V) [LocallyOfFiniteType (gm q)] [QuasiCompact (gm q)] [IsSeparated (gm q)], IsPullback (gm a) (gm q) (gm g) (gm j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (h : V ⟶ S) [LocallyOfFiniteType (gm h)] [QuasiCompact (gm h)] [IsSeparated (gm h)]
        [SmoothOfRelativeDimension 1 (gm h)] [IsAffineHom (gm h)],
        gm j ≫ f = gm h ≫ s → ∀ (N : CompactificationOf (Over.mk (gm q ≫ gm h))),
        ∃ O₀ : S.obj.Opens, (O₀ : Set S.obj).Nonempty ∧ ∀ U : S.obj.Opens, U ≤ O₀ →
          ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (z : GeometricPoint U.toScheme) (i : ℤ),
            FiniteLissePrecisionAt ι ψ z (raw q a h N U i) ∧ isRealizableCharacterTower ι ψ z (U.ι ≫ s) (raw q a h N U i) := by
  have : Smooth (gm g) := SmoothOfRelativeDimension.smooth 1 _
  exact signedOuterCurveComposite_of_stableRows ι ψ r u unit two et x B hA W g J f odd p n card hp S s
    (signedCurveRows_stableModelsOnOpen ι ψ r u unit two et x B hA W g J f odd p n card hp)

end DimensionGrowth.Deligne
