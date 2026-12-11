/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedGenericOneRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightNormalImageRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightOpenReducedRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericOneNormalChart

/-! Descent of the actual selected tower from a smooth locus on the
reduced pullback by a finite radicial parameter cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf AlgebraicGeometry.SmallEtale Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    {X S : Scheme.{0}} [IsNoetherian X] [IrreducibleSpace X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

include unit two odd in
/-- For irreducible sources, the original selected rows of bounded generic
dimension descend from the case admitting a nonempty smooth source open. -/
theorem selectedOrderRows_of_radicialSmoothLoci (n : ℕ)
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ n)
    (smoothCase : ∀ {Y T : Scheme.{0}} [IsNoetherian Y] [IrreducibleSpace Y]
      [IsIntegral T] [IsNormal T] [IsAffine T]
      (h : T ⟶ Spec (.of K)) [LocallyOfFiniteType h] (a : Y ⟶ Spec (.of A))
      (q : Y ⟶ T) [IsSeparated q] [LocallyOfFiniteType q] (M : CompactificationOf (Over.mk q)),
      topologicalKrullDim (q.fiber (genericPoint T)) ≤ n →
      ∀ U : Y.Opens, (U : Set Y).Nonempty → Smooth (U.ι ≫ q) →
        denseCompactOrderRows ι ψ h q M ((D) ⋙ pull a)) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,W,wa,_,norm,iw,bound,geo⟩ :=
    exists_radicialNormalChart_of_genericDimension f g n dim
  let τ := θ ≫ V.ι
  have : LocallyOfFiniteType θ := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType θ).mp fin).2
  have : LocallyOfFiniteType τ := locallyOfFiniteType_comp θ V.ι
  let P := pullback τ g
  let b : P ⟶ X := pullback.snd τ g
  let h : P ⟶ T := pullback.fst τ g
  let Z := P.nilradical.subscheme
  let z : Z ⟶ P := P.nilradical.subschemeι
  have : IsSeparated h := inferInstanceAs (IsSeparated (pullback.fst τ g))
  have : LocallyOfFiniteType h := inferInstanceAs (LocallyOfFiniteType (pullback.fst τ g))
  have : QuasiCompact h := inferInstanceAs (QuasiCompact (pullback.fst τ g))
  have : IsClosedImmersion z := inferInstanceAs (IsClosedImmersion P.nilradical.subschemeι)
  have : Surjective z := ((universalHomeomorphism_iff_integral_universallyInjective_surjective z).mp
    (universalHomeomorphism_nilradical_subschemeι P)).2.2
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (τ ≫ f)
  have : IsNoetherian T := ⟨⟩
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian h
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian P := ⟨⟩
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := ⟨⟩
  let U := (z ≫ h) ⁻¹ᵁ W
  let q := (z ≫ h) ∣_ W
  let a := U.ι ≫ z ≫ b
  let f' := W.ι ≫ τ ≫ f
  have : IsAffine W.toScheme := wa
  have : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  have : IsNoetherian W.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := ⟨⟩
  have : IsSeparated q := inferInstanceAs (IsSeparated ((z ≫ h) ∣_ W))
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType ((z ≫ h) ∣_ W))
  have : QuasiCompact q := quasiCompact_of_compactSpace _
  have : LocallyOfFiniteType f' := locallyOfFiniteType_comp W.ι (τ ≫ f)
  have sq : IsPullback b h g τ := (IsPullback.of_hasPullback τ g).flip
  have sq' : IsPullback U.ι q (z ≫ h) W.ι := (isPullback_morphismRestrict _ W).flip
  let L := (J.baseChange sq).restrictClosed z
  let M := L.baseChange sq'
  have good : denseCompactOrderRows ι ψ f' q M ((D) ⋙ pull (a ≫ s)) := by
    rcases geo with low | ⟨ir,E,en,sm⟩
    · let B := BigEtaleSite.ofSet ({W.toScheme} : Set Scheme.{0})
      let N := B.obj W.toScheme (BigEtaleSite.contains_ofSet _ (Set.mem_singleton _))
      have : IsIntegral N.obj := iw
      have : IsNormal N.obj := norm
      have : IsAffine N.obj := wa
      exact selectedGenericOne_compactOrderRows (S:=N) r u unit two et C ι ψ odd B f' (a ≫ s) q M (low.trans (by decide))
    · have : IrreducibleSpace U.toScheme := ir
      exact smoothCase f' (a ≫ s) q M bound E en sm
  obtain ⟨E,ea,⟨t,mem⟩,rows⟩ := good
  have : Nonempty E.toScheme := ⟨⟨t,mem⟩⟩
  have : IsIntegral E.toScheme := isIntegral_of_isOpenImmersion E.ι
  have : IsNormal E.toScheme := isNormal_of_isOpenImmersion E.ι
  let x := geometricPointAt E.toScheme ⟨t,mem⟩
  let H := W.ι ''ᵁ E
  have : IsNormal H.toScheme := isNormal_of_isOpenImmersion (W.ι.isoImage E).inv
  have : Nonempty H.toScheme := ⟨⟨W.ι t,W.ι.apply_mem_image_iff.mpr mem⟩⟩
  have : IsIntegral H.toScheme := isIntegral_of_isOpenImmersion H.ι
  let y := geometricPointAt H.toScheme ⟨W.ι t,W.ι.apply_mem_image_iff.mpr mem⟩
  let D₀ := (D) ⋙ pull s
  have ann (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D₀.obj t)=0 :=
    ⟨2^(t.unop+1), by positivity, EtaleCompactSections.coefficientAnnihilator_map (pull s)
      (selectedOrderDiagram_exponent r u C ι ψ et t)⟩
  apply finiteRealizableOpen_of_radicialChart ι ψ f V ne θ H y (fun i : ℤ ↦ D₀ ⋙ lowerShriekHomology (O) g J i)
  intro i
  apply finiteRealizableOnOpen_normalImage ι ψ (τ ≫ f) _ W.ι E x y
  let e := Functor.isoWhiskerLeft (D) (etaleModuleInverseImageCompIso (O) a s) ≪≫ (Functor.associator _ _ _).symm
  let eq := Functor.isoWhiskerRight e (lowerShriekHomology (O) q M i) ≪≫
    openReducedBaseChange_compactRowIso sq z sq' J L M D₀ ann i
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal x (E.ι ≫ f')
    (Functor.isoWhiskerRight eq (pull E.ι)) (rows x i).1 (rows x i).2

end DimensionGrowth.Deligne
