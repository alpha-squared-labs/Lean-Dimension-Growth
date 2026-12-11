/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightNoetherianSourceInduction
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightExcisionCommonOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericEmptyRows
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator

/-! A source-local criterion for all compact rows of the original coefficient
tower. Every step uses the actual inverse image and compatible torsion diagrams. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.ConstantSheaf CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
set_option maxRecDepth 1800
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X S : Scheme.{0}} (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" a:arg => etaleModuleInverseImage.{0,0} (O) (a)
local notation "rows" b:arg J:arg i:arg => lowerShriekHomology (O) (b) (J) (i)

/-- One common affine parameter open for every integral compact degree and
all its geometric marks. -/
@[expose] def denseCompactOrderRows (g : X ⟶ S) (J : CompactificationOf (Over.mk g))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) : Prop :=
  ∃ W : S.Opens, IsAffineOpen W ∧ (W : Set S).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
    finiteRealizableOnOpen ι ψ f (D ⋙ rows g J i) W y

/-- Test a locally closed source using any presentation of the pulled-back
coefficient tower, and any compactification of the restricted map. -/
@[expose] def immersedOrderRowTest (g : X ⟶ S) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) {Y : Scheme.{0}} (a : Y ⟶ X) : Prop :=
  ∀ (b : Y ⟶ S), b=a ≫ g → ∀ [IsSeparated b] [LocallyOfFiniteType b] (J : CompactificationOf (Over.mk b))
    (E : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) Y), (E ≅ (D ⋙ pull a)) → (∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (E.obj t)=0) → denseCompactOrderRows ι ψ f b J E

variable [IsNoetherian X] [IsNoetherian S] [IsIntegral S] [IsNormal S] [IsAffine S]
    (g : X ⟶ S) [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))
variable (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
variable (tors : ∀ t : ℕᵒᵖ, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)

private theorem emptyImmersedRowTest {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y] [IsEmpty Y] : immersedOrderRowTest ι ψ f g D a := by
    intro b _ _ _ J E e exp
    refine ⟨⊤,isAffineOpen_top S,Set.univ_nonempty,?_⟩
    intro ir x i
    exact zeroCharacterTower_realizable ι ψ isGeometricallyUnibranch_of_isNormal x ((⊤ : S.Opens).ι ≫ f) _
      (fun t ↦ (pull (⊤ : S.Opens).ι).map_isZero ((rows b J i).map_isZero (isZero_etaleModules_of_isEmpty (O) Y (E.obj t))))

private theorem combineImmersedRowTests {Y Z : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y] (U : Y.Opens)
      (c : Z ⟶ Y) [IsClosedImmersion c] [IsNoetherian Z] (cover : Set.range U.ι.base=(Set.range c.base)ᶜ)
      (op : immersedOrderRowTest ι ψ f g D (U.ι ≫ a)) (cl : immersedOrderRowTest ι ψ f g D (c ≫ a)) : immersedOrderRowTest ι ψ f g D a := by
    intro b eq _ _ L E e exp
    have : IsLocallyNoetherian Y := @IsNoetherian.toIsLocallyNoetherian Y inferInstance
    have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : IsNoetherian U.toScheme := ⟨⟩
    have : LocallyOfFiniteType c := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType c).mp inferInstance).2
    let iso {V : Scheme.{0}} (u : V ⟶ Y) : (E ⋙ pull u) ≅ D ⋙ pull (u ≫ a) :=
      Functor.isoWhiskerRight e (pull u) ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso (O) u a).symm
    have ex {V : Scheme.{0}} (u : V ⟶ Y) (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((E ⋙ pull u).obj t)=0 := by
      obtain ⟨m,pos,ann⟩ := exp t
      exact ⟨m,pos,EtaleCompactSections.coefficientAnnihilator_map (pull u) ann⟩
    obtain ⟨A,_,⟨x,hx⟩,first⟩ := op (U.ι ≫ b) (by rw [Category.assoc,←eq]) (L.restrictOpen U.ι) (E ⋙ pull U.ι) (iso U.ι) (ex U.ι)
    obtain ⟨C,_,⟨z,hz⟩,second⟩ := cl (c ≫ b) (by rw [Category.assoc,←eq]) (L.restrictClosed c) (E ⋙ pull c) (iso c) (ex c)
    have : Nonempty A.toScheme := ⟨⟨x,hx⟩⟩
    have : Nonempty C.toScheme := ⟨⟨z,hz⟩⟩
    have : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
    have : IsIntegral C.toScheme := isIntegral_of_isOpenImmersion C.ι
    let x' := geometricPointAt A.toScheme ⟨x,hx⟩
    let z' := geometricPointAt C.toScheme ⟨z,hz⟩
    exact characterExcision_denseCompactRows ι ψ U.ι c cover b f L (L.restrictOpen U.ι) (L.restrictClosed c) E
      exp ⟨A,inferInstance,x',first x'⟩ ⟨C,inferInstance,z',second z'⟩

include tors in
/-- On a Noetherian source, compact realizability on one nonempty open in
every nonempty closed subscheme suffices, with all rows and marks recovered
on one parameter open by repeated excision. -/
theorem denseCompactOrderRows_of_sourceCharts
    (piece : ∀ {Y : Scheme.{0}} (a : Y ⟶ X) [IsClosedImmersion a] [IsNoetherian Y] [Nonempty Y],
      ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ immersedOrderRowTest ι ψ f g D (U.ι ≫ a)) :
    denseCompactOrderRows ι ψ f g J D := by
  have all := noetherianSource_openClosedInduction (X:=X) (fun {_} a ↦ immersedOrderRowTest ι ψ f g D a)
    (fun a ↦ emptyImmersedRowTest ι ψ f g D a) (@piece) (by
      intro Y Z a _ _ U c _ _ cover op cl
      exact combineImmersedRowTests ι ψ f g D a U c cover op cl)
  exact all g (Category.id_comp g).symm J D (D.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft D (etaleModuleInverseImageIdIso (O) X).symm) tors

end DimensionGrowth.Deligne
