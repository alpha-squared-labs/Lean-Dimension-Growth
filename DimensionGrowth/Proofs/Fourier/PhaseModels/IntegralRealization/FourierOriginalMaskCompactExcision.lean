/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierActualMaskExcision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMaskedAmbient

/-! Compact excision using the original parameter pushouts, with étale
invariance across any nonreduced algebraic zero masks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Transport
variable (Λ : Type) [CommRing Λ] {S X V A : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
local notation "D" W:arg => EtaleModules.{0,0} Λ W
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "sing" X:arg => DerivedCategory.Plus.singleFunctor (D X) 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (D S) i

/-- The compact cohomology on a reduced leaf with the restriction of the
original complex agrees with that on the full scheme-theoretic cell. -/
def reducedSignedMask_compactIso (e : V ⟶ A) [IsFinite e] [UniversalHomeomorphism e]
    (u : V ⟶ X) (h : A ⟶ X) (comp : e ≫ h = u) (f : A ⟶ S)
    [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f] (J : CompactificationOf (Over.mk f))
    (v : V ⟶ S) (fac : v = e ≫ f) (C : CompactificationOf (Over.mk v))
    (F : D X) (tors : isTorsionPlus.{0,0} Λ A ((sing A).obj ((pb h).obj F)))
    (M : DerivedCategory.Plus (D V)) (iso : M ≅ (sing V).obj ((pb u).obj F)) (i : ℤ) :
    PhasePair.relativeCompactCohomology Λ f J ((pb h).obj F) i ≅
      ((H i).obj ((derivedLowerShriek.{0,0} v C Λ).obj M)) := by
  subst v
  let T := (Functor.const (Discrete Unit)).obj ((pb h).obj F)
  let E := (finiteHomeomorphism_compactDiagram Λ e f J C T (fun _ ↦ tors)).app (Discrete.mk ())
  let cmp := (etaleModuleInverseImageCompObjIso Λ e h F).symm ≪≫
    eqToIso (congrArg (fun m ↦ (pb m).obj F) comp)
  exact (H i).mapIso (E ≪≫ (derivedLowerShriek.{0,0} (e ≫ f) C Λ).mapIso
    ((sing V).mapIso cmp ≪≫ iso.symm))
end Transport

variable {b p n : ℕ} (s : IntegralPatternFormat b) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "baseRing" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "baseX" => Spec (.of (baseRing))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "cellMap" a:arg => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (weight))
local notation "src" a:arg => originalParameterCellInclusion s a θ Q h
local notation "T₀" a:arg => originalParameterCellRing s a θ Q h
local notation "base" a:arg => (originalParameterCellMap s a θ Q h).comp (Polynomial.C : baseRing →+* Polynomial (baseRing))
local notation "α" => originalComponentParameterMap s θ Q h
local notation "proj" => sp (rename (R:=rows) (keep)).toRingHom
local notation "O" => originalSignedGraphWeightOpen p n s
local notation "row" i:arg => integralPatternTest s (p+n+2) i
local notation "H" Λ:arg i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (baseX)) i

/-- The real recursive leaf condition follows from lissity on the original
mask pushouts. Raw cells can carry nilpotents and can be empty. -/
theorem lisseCompactOnCells_of_originalParameterCells
    {Y : Scheme.{0}} [IsReduced Y] [TopologicalSpace.NoetherianSpace Y] (c : Y ⟶ (O).toScheme)
    (f : Y ⟶ baseX) (ambient : IsPullback c f ((O).ι ≫ proj) (sp (α))) (C : CompactificationOf (Over.mk f))
    (Λ : Type) [CommRing Λ] (F : EtaleModules.{0,0} Λ Y)
    (native : ∀ (a : Finset (Fin s.1.val)) (v : Spec (T₀ a) ⟶ Y),
      v ≫ c ≫ (O).ι = (sp (src a)) ≫ sp (cellMap a) → v ≫ f = sp (base a) →
      Set.range v = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ ((c ≫ (O).ι) y).asIdeal} →
      let G := (etaleModuleInverseImage.{0,0} Λ v).obj F
      isTorsionPlus.{0,0} Λ (Spec (T₀ a)) ((DerivedCategory.Plus.singleFunctor _ 0).obj G) ∧
      ∀ (J : CompactificationOf (Over.mk (sp (base a)))) (i : ℤ),
        IsFiniteTypeLocallyConstant Λ (baseX).smallEtaleTopology (PhasePair.relativeCompactCohomology Λ (sp (base a)) J G i))
    {Z : Scheme.{0}} (g : Z ⟶ baseX) :
    lisseCompactOnCells Λ g s.1.val f C ((DerivedCategory.Plus.singleFunctor _ 0).obj F)
      (fun i ↦ (c ≫ (O).ι) ⁻¹ᵁ PrimeSpectrum.basicOpen (row i)) := by
  apply lisseCompactOnCells_of_fullMasks Λ g _ f C _ F _ (Iso.refl _)
  intro m V _ u _ img w fac J M iso i
  classical
  let a := Finset.univ.filter (fun j ↦ m j = false)
  obtain ⟨v,vc,vf,immers,range⟩ := originalParameterCell_maskInclusion s a θ Q h c f ambient
  have same : Set.range u = Set.range v := by
    rw [img,range]
    ext y
    change (∀ j, row j ∉ ((c ≫ (O).ι) y).asIdeal ↔ m j = true) ↔
      ∀ j, j ∈ a ↔ row j ∈ ((c ≫ (O).ι) y).asIdeal
    apply forall_congr'
    intro j
    cases hm : m j <;> simp [a,hm]
  obtain ⟨e,ev,fin,univ⟩ := reducedSignedLeaf_finiteHomeomorphism v u same
  have wp : w = e ≫ sp (base a) := by rw [←vf,←Category.assoc,ev,fac]
  have := integralSignedCellProjection_finitePresentation s a (weight) (keep)
  have sq := originalParameterCell_parameterSquare s a θ Q h
  have : LocallyOfFiniteType (sp (base a)) := by
    have bmap : sp (base a) = (sp (originalParameterCellMap s a θ Q h)) ≫ Spec.algebraMap (baseRing) (Polynomial (baseRing)) := by
      rw [Spec.algebraMap,←Spec.map_comp]; rfl
    rw [bmap]
    exact MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) sq inferInstance
  let j₀ := (hasCompactification_of_compactSpace_quasiSeparatedSpace (sp (base a))).choose
  have good := native a v vc vf range
  let cmp := reducedSignedMask_compactIso Λ e u v ev (sp (base a)) j₀ w wp J F good.1 M iso i
  exact Katz.finiteTypeLisse_inverseImage g _ _ (isFiniteTypeLocallyConstant_congr _ _ cmp (good.2 j₀ i))

end DimensionGrowth.Fourier
