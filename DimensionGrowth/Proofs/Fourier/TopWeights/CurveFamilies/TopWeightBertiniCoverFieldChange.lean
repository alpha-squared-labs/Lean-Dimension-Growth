/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniArithmeticDivisor
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniNormalCoverComponent
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalizationPurelyInseparable

/-! Arithmetic and geometric models of a cover with the same
finite-subfield parameters in a marked linear system. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini Stacks.EtaleCohomology
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

private def coverConstantIso (D : FamilyDivisors.{0,0}) {Y : Scheme.{0}} (g : Y ⟶ D.X)
    (K : Type) [Field K] [Algebra D.k K] : pullback g (D.baseChangeToX K) ≅
      pullback (g ≫ D.toBase) (Spec.algebraMap D.k K) :=
  ((IsPullback.of_hasPullback g (D.baseChangeToX K)).flip.paste_horiz (D.isPullback_baseChange K).flip).flip.isoPullback

private theorem bertiniCover_normalOverField (D : FamilyDivisors.{0,0}) [PerfectField D.k]
    {Y : Scheme.{0}} [IsNormal Y] (g : Y ⟶ D.X) (K : Type) [Field K] [Algebra D.k K] :
    IsNormal (pullback g (D.baseChangeToX K)) := by
  have hn := isGeometricallyNormal_of_isNormal_of_perfectField D.k (g ≫ D.toBase)
  have allFields : ∀ (L : Type) [Field L] [Algebra D.k L], IsNormal (pullback (g ≫ D.toBase) (Spec.algebraMap D.k L)) :=
    ((geometricallyNormal_tfae D.k Y (g ≫ D.toBase)).out 1 2).mp hn
  have := allFields K
  exact isNormal_of_iso (coverConstantIso D g K)

/-- If a parameter in a finite subfield cuts an irreducible member in one
geometric component of the total cover, then its actual arithmetic divisor
has irreducible preimage in every arithmetically irreducible model of
that cover over the subfield. -/
theorem bertiniCover_descendSection (D : FamilyDivisors.{0,0}) {Y : Scheme.{0}} (g : Y ⟶ D.X)
    (K Ω : Type) [Field K] [Field Ω] [Algebra D.k K] [Algebra D.k Ω] [Algebra K Ω]
    [IsScalarTower D.k K Ω] [Algebra.IsAlgebraic K Ω]
    [IrreducibleSpace (pullback g (D.baseChangeToX K) : Scheme.{0})]
    (Z : irreducibleComponents (pullback g (D.baseChangeToX Ω) : Scheme.{0}))
    (a : Fin (Module.finrank D.k D.V) → K) (irr :
      let A := D.baseChangeFamily Ω
      IsIrreducible (pullback.snd g (D.baseChangeToX Ω) ⁻¹' A.divisorSet
        (∑ i, (show A.k from algebraMap K Ω (a (finCongr (D.finrank_baseChangeFamily Ω) i))) • A.basis i) ∩ Z.val)) :
    IsIrreducible (pullback.snd g (D.baseChangeToX K) ⁻¹' (D.specializedDivisor K a).supportSet) := by
  let φ := bertiniFieldProjection D K Ω
  let right := IsPullback.of_hasPullback g (D.baseChangeToX K)
  have outer : IsPullback (pullback.fst g (D.baseChangeToX Ω)) (pullback.snd g (D.baseChangeToX Ω))
      g (φ ≫ D.baseChangeToX K) := by
    rw [show φ ≫ D.baseChangeToX K = _ from bertiniFieldProjection_comp D K Ω]
    exact IsPullback.of_hasPullback _ _
  let left := IsPullback.of_right' outer right
  let π := right.lift (pullback.fst g (D.baseChangeToX Ω)) (pullback.snd g (D.baseChangeToX Ω) ≫ φ)
    (by rw [outer.w,Category.assoc])
  have sq : IsPullback π (pullback.snd g (D.baseChangeToX Ω)) (pullback.snd g (D.baseChangeToX K)) φ := left
  have properties := bertiniFieldProjection_integralFlat D K Ω
  have : IsIntegralHom π := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip properties.1
  have : Flat π := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip properties.2
  apply irreducibleSection_of_oneComponent π Z
  dsimp only at irr
  rw [bertiniFieldProjection_divisorSet D K Ω a] at irr
  have eqT : π ⁻¹' (pullback.snd g (D.baseChangeToX K) ⁻¹' (D.specializedDivisor K a).supportSet) =
      pullback.snd g (D.baseChangeToX Ω) ⁻¹' (φ ⁻¹' (D.specializedDivisor K a).supportSet) := by
    ext x
    have he := congrArg (fun t : pullback g (D.baseChangeToX Ω) ⟶ D.baseChange K ↦ t x) sq.w
    exact iff_of_eq (congrArg (fun z ↦ z ∈ (D.specializedDivisor K a).supportSet) he)
  exact eqT ▸ irr

/-- One finite extension of degree coprime to a closed degree on the prescribed
cover carries a member of the original linear system with irreducible arithmetic
inverse image. The geometric divisor downstairs is irreducible, and every
parameter coefficient is nonzero in the original basis. -/
theorem exists_arithmeticBertiniCoverDivisor (D : FamilyDivisors.{0,0}) [Finite D.k] (h : D.Hypotheses)
    {Y : Scheme.{0}} [IsNormal Y] [ConnectedSpace Y] (g : Y ⟶ D.X) [IsFinite g] [Etale g]
    (y : closedPoints Y) (lower : ℕ) :
    let Ω := AlgebraicClosure D.k
    let A := D.baseChangeFamily Ω
    ∃ (K : Type) (_ : Field K) (_ : Algebra D.k K) (_ : Finite K),
      lower < Module.finrank D.k K ∧ (Module.finrank D.k K).Coprime (residueDegree (g ≫ D.toBase) y.val) ∧
      ∃ (j : K →ₐ[D.k] Ω) (a : Fin (Module.finrank D.k D.V) → K), (∀ i, a i ≠ 0) ∧
        IsIrreducible (pullback.snd g (D.baseChangeToX K) ⁻¹' (D.specializedDivisor K a).supportSet) ∧
        IsIrreducible (A.divisorSet (∑ i, (show A.k from j (a (finCongr (D.finrank_baseChangeFamily Ω) i))) • A.basis i)) := by
  classical
  let Ω := AlgebraicClosure D.k
  let A := D.baseChangeFamily Ω
  let cover (L : Type) [Field L] [Algebra D.k L] := pullback g (D.baseChangeToX L)
  let q (L : Type) [Field L] [Algebra D.k L] := pullback.snd g (D.baseChangeToX L)
  have : LocallyOfFiniteType D.toBase := h.locallyOfFiniteType
  have lft (L : Type) [Field L] [Algebra D.k L] : LocallyOfFiniteType ((q L) ≫ D.baseChangeToSpec L) := by
    have : LocallyOfFiniteType (D.baseChangeToSpec L) := MorphismProperty.pullback_snd D.toBase (Spec.algebraMap D.k L) h.locallyOfFiniteType
    exact locallyOfFiniteType_comp _ _
  have normal (L : Type) [Field L] [Algebra D.k L] : IsNormal (cover L) := bertiniCover_normalOverField D g L
  have noeth (L : Type) [Field L] [Algebra D.k L] : IsLocallyNoetherian (cover L) :=
    LocallyOfFiniteType.isLocallyNoetherian ((q L) ≫ D.baseChangeToSpec L)
  have surj : Surjective (D.baseChangeToX Ω) := MorphismProperty.pullback_fst _ _
    ((flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  have sy := MorphismProperty.pullback_fst g _ surj
  have : Nonempty (cover Ω) := ⟨(sy.1 y.val).choose⟩
  have : IsFinite (q Ω) := MorphismProperty.pullback_snd _ _ ‹IsFinite g›
  have : Etale (q Ω) := MorphismProperty.pullback_snd _ _ ‹Etale g›
  obtain ⟨Z,N,good⟩ := normalCover_bertini_section_inComponent_units D h Ω (q Ω)
  have : IrreducibleSpace D.parameterBase := D.irreducibleSpace_parameterBase
  let P := fun (K : Type) [Field K] [Algebra D.k K] (_ : TensorProduct D.k D.V K) ↦ True
  have gen : D.ForGeneral P := ⟨⊤,Set.univ_nonempty,fun _ _ _ _ _ ↦ trivial⟩
  obtain ⟨K,kf,alg,fin,deg,cop,conn,-⟩ :=
    bertiniGeneral_exists_withConnectedBaseChange D (g ≫ D.toBase) y P gen (max lower N)
  let j : K →ₐ[D.k] Ω := IsAlgClosed.lift
  let : Algebra K Ω := j.toRingHom.toAlgebra
  have : IsScalarTower D.k K Ω := IsScalarTower.of_algebraMap_eq (fun t ↦ (j.commutes t).symm)
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K:=D.k) K
  let : Fintype D.k := Fintype.ofFinite _
  have large : N < Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K:=D.k)]
    exact ((Nat.le_max_right _ _).trans_lt deg).trans (Nat.lt_pow_self
      (by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α:=D.k))))
  obtain ⟨b,nb,cut⟩ := good K j.toRingHom large
  let reindex := finCongr (D.finrank_baseChangeFamily Ω)
  let a := b ∘ reindex.symm
  have coords (i) : a (reindex i) = b i := congrArg b (reindex.symm_apply_apply i)
  have irr : IsIrreducible ((q Ω) ⁻¹' A.divisorSet (∑ i, (show A.k from j (a (reindex i))) • A.basis i) ∩ Z.val) := by
    simp only [coords]
    exact cut
  have : ConnectedSpace (cover K) := (Scheme.homeoOfIso (coverConstantIso D g K)).connectedSpace_iff.mpr conn
  have : IrreducibleSpace (cover K) := irreducible_normalConnectedCover (cover K)
  refine ⟨K,kf,alg,fin,(Nat.le_max_left _ _).trans_lt deg,cop,j,a,fun i ↦ nb _,?_,?_⟩
  · exact bertiniCover_descendSection D g K Ω Z a irr
  · have : GeometricallyIrreducible A.toBase := (bertiniHypotheses_algebraicBaseChange D h Ω).geometricallyIrreducible
    have : IrreducibleSpace (D.baseChange Ω) := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.toBase
    have : Flat (q Ω) := (Etale.iff_flat_and_formallyUnramified.mp ‹Etale (q Ω)›).1
    exact irreducibleSection_of_oneComponent (q Ω) Z _ irr

end DimensionGrowth
